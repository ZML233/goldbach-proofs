import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Tactic.Ring
import Conjectures.Erdos.MerelMaximalWeil.M006
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M023
import Conjectures.Erdos.MerelMaximalWeil.M024
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M041
import Conjectures.Erdos.MerelMaximalWeil.M042
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M055
import Conjectures.Erdos.MerelMaximalWeil.M062
import Conjectures.Erdos.MerelMaximalWeil.M083
import Conjectures.Erdos.MerelMaximalWeil.M089
import Conjectures.Erdos.MerelMaximalWeil.M093
import Conjectures.Erdos.MerelMaximalWeil.M096
import Conjectures.Erdos.MerelMaximalWeil.M099
import Conjectures.Erdos.MerelMaximalWeil.M100
import Conjectures.Erdos.MerelMaximalWeil.M101
import Conjectures.Erdos.MerelMaximalWeil.M102

section Src_DotTwoActualChevalleyExistenceDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open GoodReductionJacobian NeronModelInfra
open scoped CategoryTheory.MonObj

namespace DotTwoMerel.MarkedChevalleyActionDraft
noncomputable section
universe u

set_option maxHeartbeats 90000 in
theorem exists_actual_chevalley_of_not_proper {k : Type u} [Field k] [IsAlgClosed k]
    (G : CG k) [IsSeparated G.X.hom] [QuasiCompact G.X.hom] [ConnectedSpace G.X.left]
    (d : ℕ) [SmoothOfRelativeDimension d G.X.hom] (hnp : ¬ IsProper G.X.hom) :
    Nonempty (ActualChevalley G) := by
  let L : RelativeGroupLaw k G.X.hom := relativeGroupLawOfBundledCommGrp G
  have hc : L.IsCommutative := relativeGroupLawOfBundledCommGrp_comm G
  have raw :=
    @RelativeGroupLaw.exists_isAffine_isClosedImmersion_abelianSchemePropertyBundle_of_not_isProper_degree_free
      k ‹Field k› ‹IsAlgClosed k› G.X.left G.X.hom ‹IsSeparated G.X.hom›
      ‹QuasiCompact G.X.hom› ‹ConnectedSpace G.X.left› L hc d
      ‹SmoothOfRelativeDimension d G.X.hom› hnp
  obtain ⟨W, i, LW, h, V, fV, LV, a, q, hi, hWa, hWc, hWs, hWcomm, him,
    hV, hVs, hVcomm, hqm, hqs, hsurj, hker, -, hh⟩ := raw
  let _ : IsProper fV := hV.proper
  let _ : Smooth fV := hV.smooth
  let _ : Surjective q.1 := hsurj
  let _ : ConnectedSpace V := q.1.surjective.connectedSpace q.1.continuous
  have hVgc : GeometricallyConnected fV :=
    AbelianVarieties.NOSProofs.ChevalleyAssembly.Assembly.geometricallyConnected_of_connectedSpace LV
  exact ⟨@actualChevalleyOfRelative k ‹Field k› G W V i LW h fV LV a q hi hWa hWc hWs hWcomm him
    hV.proper hVs hVcomm hVgc hqm hqs hsurj hker hh⟩

end
end DotTwoMerel.MarkedChevalleyActionDraft

end Src_DotTwoActualChevalleyExistenceDraft

section Src_DotTwoAffineProperCharacterDraft

open AlgebraicGeometry CategoryTheory Opposite WithConv
open GoodReductionJacobian
open scoped TensorProduct CategoryTheory.MonObj

namespace DotTwoMerel
noncomputable section
universe u

private theorem exists_positive_coalgebra_coefficients
    (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] :
    ∃ (n : ℕ) (_ : Nonempty (Fin n)) (a : Matrix (Fin n) (Fin n) H),
      (∀ i j, Coalgebra.comul (R := k) (a i j) = ∑ l, a i l ⊗ₜ[k] a l j) ∧
      (∀ i j, Coalgebra.counit (R := k) (a i j) = if i = j then 1 else 0) ∧
      Algebra.adjoin k (Set.range (Function.uncurry a)) = ⊤ := by
  obtain ⟨n, a, hΔ, hε, hgen⟩ := exists_faithful_coalgebra_coefficientMatrix k H
  let a' : Matrix (Fin (n + 1)) (Fin (n + 1)) H :=
    Matrix.of fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
      (fun i' => Fin.cases 0 (a i') j) i
  have ha00 : a' 0 0 = 1 := rfl
  have ha0s (j : Fin n) : a' 0 j.succ = 0 := rfl
  have has0 (i : Fin n) : a' i.succ 0 = 0 := rfl
  have hass (i j : Fin n) : a' i.succ j.succ = a i j := rfl
  refine ⟨n + 1, inferInstance, a', ?_, ?_, ?_⟩
  · intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp [Fin.sum_univ_succ, ha00, ha0s, has0, Bialgebra.comul_one,
          Algebra.TensorProduct.one_def]
      · simp [Fin.sum_univ_succ, ha00, ha0s, hass]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp [Fin.sum_univ_succ, ha00, has0, hass]
      · simp [Fin.sum_univ_succ, ha0s, has0, hass, hΔ]
  · intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp [ha00]
      · simp [ha0s, Ne.symm (Fin.succ_ne_zero j')]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp [has0]
      · simp [hass, hε]
  · apply top_unique
    rw [← hgen]
    apply Algebra.adjoin_mono
    rintro _ ⟨⟨i,j⟩, rfl⟩
    exact ⟨(i.succ,j.succ), hass i j⟩

theorem affineSmoothConnected_into_proper_eq_unit
    (k H : Type u) [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
    [Coalgebra.IsCocomm k H] [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
    [Module.Free ℤ (AffineCharacter k H)] [Module.Finite ℤ (AffineCharacter k H)]
    (p : ℕ) [CharP k p] [Fact p.Prime]
    (B : CommGrp (Over (Spec (CommRingCat.of k)))) [IsProper B.X.hom]
    (g : affineFrobeniusCommGrp k H ⟶ B) :
    g.hom.hom.hom = 1 := by
  let : IsReduced H := Algebra.Smooth.isReduced_of_field (K := k)
  let : Algebra.Smooth k (H ⊗[k] H) := Algebra.Smooth.comp k H _
  let : IsReduced (H ⊗[k] H) := Algebra.Smooth.isReduced_of_field (K := k)
  let : PreconnectedSpace (affineFrobeniusCommGrp k H).X.left :=
    inferInstanceAs (PreconnectedSpace (PrimeSpectrum H))
  let : IsReduced (affineFrobeniusCommGrp k H).X.left :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of H)))
  let : LocallyOfFiniteType (affineFrobeniusCommGrp k H).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (Spec (CommRingCat.of H) ↘ Spec (CommRingCat.of k)))
  obtain ⟨n, hn, a, hΔ, hε, hg⟩ := exists_positive_coalgebra_coefficients k H
  let : Nonempty (Fin n) := hn
  obtain ⟨m, u, hu⟩ := affineGroupPowerPullback_factors_through_characters k H p a hΔ hε hg
  obtain ⟨r, j, q, hq⟩ :=
    affineCharacterFactor_through_splitTorusAlgebra k H _ u hu
  have hpow : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero
  have hfinite := PositiveCharMultiplicationDraft.isFinite_schemeKerStr_of_ne_zero p
    (relativeGroupLawOfBundledCommGrp B) (relativeGroupLawOfBundledCommGrp_comm B) (p ^ m) hpow
  exact affineFrobeniusHom_eq_unit_of_finite_powerKernel k H j q hq B g hfinite

abbrev affineHopfEndUnderlying {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (f : H →ₐc[k] H) :
    (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)) ⟶
      (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)) :=
  Spec.mapMulEquiv (R := k) (S := H) (T := H) (toConv f.toAlgHom)

theorem affineHopfEnd_conv_of_scheme_mul {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] {f g h : H →ₐc[k] H}
    (hm : affineHopfEndUnderlying h = affineHopfEndUnderlying f * affineHopfEndUnderlying g) :
    toConv h.toAlgHom = toConv f.toAlgHom * toConv g.toAlgHom := by
  let E := Spec.mapMulEquiv (R := k) (S := H) (T := H)
  apply E.injective
  rw [map_mul]
  exact hm

theorem affineCharacter_rank_zero_of_native_action
    {k H S D : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Ring S] [DivisionRing D] [Algebra ℚ D]
    [Module.Free ℤ (AffineCharacter k H)] [Module.Finite ℤ (AffineCharacter k H)]
    (F : S → (H →ₐc[k] H)) (h1 : F 1 = BialgHom.id k H)
    (hmul : ∀ x y, F (x * y) = (F y).comp (F x))
    (hadd : ∀ x y, affineHopfEndUnderlying (F (x + y)) =
      affineHopfEndUnderlying (F x) * affineHopfEndUnderlying (F y))
    (e : D ≃ₐ[ℚ] (ℚ ⊗[ℤ] S)) {h g : ℕ} (hg : 0 < g)
    (hD : Module.finrank ℚ D = 2 * g)
    (hchar : Module.finrank ℤ (AffineCharacter k H) ≤ h) (hdim : h ≤ g) :
    Module.finrank ℤ (AffineCharacter k H) = 0 ∧ ∀ x : GroupLike k H, x = 1 := by
  let a := affineCharacterRingHom F h1 hmul (fun x y => affineHopfEnd_conv_of_scheme_mul (hadd x y))
  have hz := affineCharacter_finrank_zero a e hg hD (hchar.trans hdim)
  exact ⟨hz, affineCharacter_groupLike_eq_one hz⟩

theorem affineCharacter_rank_zero_of_frozen_end_rank
    {k H S D : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Ring S] [DivisionRing D] [Algebra ℚ D]
    (F : S → (H →ₐc[k] H)) (h1 : F 1 = BialgHom.id k H)
    (hmul : ∀ x y, F (x * y) = (F y).comp (F x))
    (hadd : ∀ x y, affineHopfEndUnderlying (F (x + y)) =
      affineHopfEndUnderlying (F x) * affineHopfEndUnderlying (F y))
    (e : D ≃ₐ[ℚ] (ℚ ⊗[ℤ] S)) {h g : ℕ} (hg : 0 < g)
    (hS : Module.finrank ℚ (ℚ ⊗[ℤ] S) = 2 * g)
    (hchar : Module.Free ℤ (AffineCharacter k H) ∧
      Module.Finite ℤ (AffineCharacter k H) ∧ Module.finrank ℤ (AffineCharacter k H) ≤ h)
    (hdim : h ≤ g) :
    Module.finrank ℤ (AffineCharacter k H) = 0 ∧ ∀ x : GroupLike k H, x = 1 := by
  obtain ⟨hfree, hfinite, hbound⟩ := hchar
  let : Module.Free ℤ (AffineCharacter k H) := hfree
  let : Module.Finite ℤ (AffineCharacter k H) := hfinite
  have hD := e.toLinearEquiv.finrank_eq.trans hS
  exact affineCharacter_rank_zero_of_native_action F h1 hmul hadd e hg hD hbound hdim

theorem affinePrimeToPPointTorsion_eq_unit_of_groupLike_trivial
    (k H : Type u) [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
    [Coalgebra.IsCocomm k H] [Algebra.Smooth k H]
    (p : ℕ) [CharP k p] [Fact p.Prime] (hchar : ∀ x : GroupLike k H, x = 1)
    (l : ℕ) (hl : l.Coprime p) (x : WithConv (H →ₐ[k] k)) (hx : x ^ l = 1) :
    x = 1 := by
  let : IsReduced H := Algebra.Smooth.isReduced_of_field (K := k)
  let : Algebra.Smooth k (H ⊗[k] H) := Algebra.Smooth.comp k H _
  let : IsReduced (H ⊗[k] H) := Algebra.Smooth.isReduced_of_field (K := k)
  obtain ⟨n, hn, a, hΔ, hε, hg⟩ := exists_positive_coalgebra_coefficients k H
  let : Nonempty (Fin n) := hn
  obtain ⟨m, q, hq⟩ := affineGroupPowerPullback_factors_through_characters k H p a hΔ hε hg
  let : Subsingleton (GroupLike k H) := ⟨fun a b => (hchar a).trans (hchar b).symm⟩
  let A := MonoidAlgebra k (GroupLike k H)
  let e : A ≃ₐ[k] k :=
    (MonoidAlgebra.bialgEquivOfSubsingleton (R := k) (GroupLike k H)).toAlgEquiv
  let i : A →ₐc[k] H := MonoidAlgebra.liftGroupLikeBialgHom
  let P := WithConv (H →ₐ[k] k)
  have hsub (v w : A →ₐ[k] k) : v = w := by
    apply AlgHom.ext
    intro z
    obtain ⟨b, rfl⟩ := e.symm.surjective z
    have he : e.symm b = algebraMap k A b := by
      simpa only [Algebra.algebraMap_self_apply] using e.symm.commutes b
    rw [he, v.commutes, w.commutes]
  have hk := hsub (x.ofConv.comp i.toAlgHom) ((1 : P).ofConv.comp i.toAlgHom)
  have hkill : x ^ (p ^ m) = 1 := by
    apply WithConv.ext
    apply AlgHom.ext
    intro z
    change (x ^ (p ^ m)) z = (1 : P) z
    rw [← rationalPoint_affineGroupPowerPullback k H x, ← hq]
    change x (i (q z)) = (1 : P) z
    have h := AlgHom.congr_fun hk (q z)
    change x (i (q z)) = (1 : P) (i (q z)) at h
    rw [h, AlgHom.convOne_apply, AlgHom.convOne_apply,
      CoalgHomClass.counit_comp_apply i, CoalgHomClass.counit_comp_apply q]
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx) (orderOf_dvd_of_pow_eq_one hkill)
  rw [(hl.pow_right m).gcd_eq_one] at hd
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)

end
end DotTwoMerel

end Src_DotTwoAffineProperCharacterDraft

section Src_DotTwoFiniteIdentityTateComparisonDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra
open scoped CategoryTheory.MonObj

namespace DotTwoMerel

noncomputable section

private def finiteFieldPointToRelativeTest
    {k L : Type} [Field k] [Field L] [Algebra k L]
    (G : CommGrp (Over (Spec (CommRingCat.of k)))) :
    Additive (finiteFieldTestObj k L ⟶ G.X) ≃+
      RelativeTestPoints (relativeGroupLawOfBundledCommGrp G)
        (relativeGroupLawOfBundledCommGrp_comm G) (finiteFieldTestObj k L).hom := by
  let T := finiteFieldTestObj k L
  let P := relativeGroupLawOfBundledCommGrp G
  letI : GrpObj (Over.mk G.X.hom) := G.grp
  letI : Group (SchemeHomOver T.hom G.X.hom) := P.pointGroup T.hom
  let u : SchemeHomOver T.hom G.X.hom ≃* (T ⟶ G.X) :=
    nativeRelativePointMulEquiv G.X.hom T.hom
  exact (mulEquivAsAdditive u).symm

def finiteFieldPointToGeometricFibre
    {k L : Type} [Field k] [Field L] [Algebra k L]
    (G : CommGrp (Over (Spec (CommRingCat.of k)))) :
    Additive (finiteFieldTestObj k L ⟶ G.X) ≃+
      nativeAdditiveFieldPoints ((Over.pullback (finiteFieldTestObj k L).hom).mapCommGrp.obj G) :=
  (finiteFieldPointToRelativeTest G).trans (relativeTestPoints_nativeFibreAddEquiv G _)

theorem finiteFieldPointToGeometricFibre_model
    {k L : Type} [Field k] [Field L] [Algebra k L]
    (G : CommGrp (Over (Spec (CommRingCat.of k))))
    (x : Additive (finiteFieldTestObj k L ⟶ G.X)) :
    (finiteFieldPointToGeometricFibre G x).toMul.left ≫
      pullback.fst G.X.hom (finiteFieldTestObj k L).hom = x.toMul.left := by
  let y := finiteFieldPointToRelativeTest G x
  have hy : (relativeTestToPoint y).1 = x.toMul.left := rfl
  exact (relativeTestPoints_nativeFibreAddEquiv_model G _ y).trans hy

theorem finiteFieldIdentityPointMap_square
    {k L : Type} [Field k] [Field L] [Algebra k L]
    {H G : CommGrp (Over (Spec (CommRingCat.of k)))} (i : H ⟶ G)
    (x : Additive (finiteFieldTestObj k L ⟶ H.X)) :
    let t := (finiteFieldTestObj k L).hom
    let J := (Over.pullback t).mapCommGrp
    finiteFieldPointToGeometricFibre (L := L) G (finiteFieldTestAdditiveMap i x) =
      nativeAdditiveFieldPointMap (J.map i) (finiteFieldPointToGeometricFibre (L := L) H x) := by
  intro t J
  let j := J.map i
  have hsq : j.hom.hom.hom.left ≫ pullback.fst G.X.hom t =
      pullback.fst H.X.hom t ≫ i.hom.hom.hom.left :=
    (ProperImageFactorizationDraft.isPullback_baseChangeMap H.X.hom G.X.hom t
      i.hom.hom.hom.left (Over.w i.hom.hom.hom)).w
  let I := finiteFieldTestAdditiveMap i (L := L)
  let ix := nativeAdditiveFieldPointMap j (finiteFieldPointToGeometricFibre H x)
  let ex := finiteFieldPointToGeometricFibre G (I x)
  change ex = ix
  apply Additive.ext
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · have hx := finiteFieldPointToGeometricFibre_model H x
    have hy := finiteFieldPointToGeometricFibre_model G (I x)
    change ex.toMul.left ≫ pullback.fst G.X.hom t =
      ((finiteFieldPointToGeometricFibre H x).toMul.left ≫ j.hom.hom.hom.left) ≫
        pullback.fst G.X.hom t
    calc
      _ = (I x).toMul.left := hy
      _ = x.toMul.left ≫ i.hom.hom.hom.left := rfl
      _ = ((finiteFieldPointToGeometricFibre H x).toMul.left ≫ pullback.fst H.X.hom t) ≫
          i.hom.hom.hom.left := congrArg (fun f => f ≫ i.hom.hom.hom.left) hx.symm
      _ = _ := (Category.assoc _ _ _).trans
        ((congrArg (fun f => (finiteFieldPointToGeometricFibre H x).toMul.left ≫ f) hsq.symm).trans
          (Category.assoc _ _ _).symm)
  · exact (Over.w ex.toMul).trans (Over.w ix.toMul).symm

theorem exists_finiteFieldIdentityTateEquiv
    {k L : Type} [Field k] [Field L] [Algebra k L]
    {H G : CommGrp (Over (Spec (CommRingCat.of k)))} (i : H ⟶ G)
    [IsOpenImmersion i.hom.hom.hom.left] [IsClosedImmersion i.hom.hom.hom.left]
    [GeometricallyConnected H.X.hom] [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
    (ℓ : ℕ) [Fact ℓ.Prime] (σ : L →ₐ[k] L) :
    ∃ E : TateModule ℓ (Additive (finiteFieldTestObj k L ⟶ H.X)) ≃ₗ[ℤ_[ℓ]]
        TateModule ℓ (Additive (finiteFieldTestObj k L ⟶ G.X)),
      E.toLinearMap = TateModule.map ℓ (finiteFieldTestAdditiveMap i) ∧
      E.toLinearMap.comp (TateModule.map ℓ (finiteFieldCoeffPointAction H σ)) =
        (TateModule.map ℓ (finiteFieldCoeffPointAction G σ)).comp E.toLinearMap := by
  let t := (finiteFieldTestObj k L).hom
  let J := (Over.pullback t).mapCommGrp
  let j := J.map i
  obtain ⟨hj, _, hr⟩ := NativeIdentityBaseChangeDraft.identity_range_baseChange (K := L) i
  let _ : IsOpenImmersion j.hom.hom.hom.left := hj
  let _ : LocallyOfFiniteType (J.obj G).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom t))
  let _ : QuasiCompact (J.obj G).X.hom :=
    inferInstanceAs (QuasiCompact (pullback.snd G.X.hom t))
  let h := nativeIdentityTateEquiv j hr ℓ
  let a := TateModule.congr ℓ (finiteFieldPointToGeometricFibre H (L := L))
  let b := TateModule.congr ℓ (finiteFieldPointToGeometricFibre G (L := L))
  let E := a.trans (h.trans b.symm)
  let I := finiteFieldTestAdditiveMap i (L := L)
  have hE : E.toLinearMap = TateModule.map ℓ I := by
    apply LinearMap.ext
    intro x
    apply b.injective
    change b (b.symm (h (a x))) = b (TateModule.map ℓ I x)
    rw [b.apply_symm_apply]
    apply Subtype.ext
    funext n
    exact (finiteFieldIdentityPointMap_square (L := L) i
      ((x : ℕ → Additive (finiteFieldTestObj k L ⟶ H.X)) n)).symm
  refine ⟨E, hE, ?_⟩
  rw [hE]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext n
  let y := (x : ℕ → Additive (finiteFieldTestObj k L ⟶ H.X)) n
  let z : finiteFieldTestObj k L ⟶ finiteFieldTestObj k L :=
    Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (finiteFieldTest_over σ)
  exact Category.assoc z y.toMul i.hom.hom.hom

end

end DotTwoMerel

end Src_DotTwoFiniteIdentityTateComparisonDraft

section Src_DotTwoFiniteResidueRetagBaseEqualityDraft

open AlgebraicGeometry CategoryTheory
open GoodReductionJacobian NeronModelInfra

namespace DotTwoMerel

theorem exists_finiteResidueTestRetag_of_eq
    {R k L : Type} [CommRing R] [Field k] [Field L] [Algebra k L]
    (A : CommGrp (Over (Spec (CommRingCat.of R))))
    (r : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (σ : L →ₐ[k] L) (a : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of R))
    (e : a = (finiteFieldTestObj k L).hom ≫ r)
    (ha : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ a = a) :
    let G := relativeGroupLawOfBundledCommGrp A
    let hc : G.IsCommutative := relativeGroupLawOfBundledCommGrp_comm A
    let B := (Over.pullback r).mapCommGrp.obj A
    let t := finiteFieldTestObj k L
    let _ : AddCommGroup (Additive (t ⟶ B.X)) := finiteFieldPointGroups B t
    ∃ E : RelativeTestPoints G hc a ≃+ Additive (t ⟶ B.X),
      E.toAddMonoidHom.comp (relativeTestRestriction G hc a a (Spec.map (CommRingCat.ofHom σ.toRingHom)) ha) =
        (finiteFieldCoeffPointAction B σ).comp E.toAddMonoidHom := by
  subst a
  intro G hc B t hB
  let _ : AddCommGroup (Additive (t ⟶ B.X)) := hB
  exact ⟨finiteResidueTestRetag A r, finiteResidueTestRetag_action A r σ ha⟩

end DotTwoMerel

end Src_DotTwoFiniteResidueRetagBaseEqualityDraft

section Src_DotTwoFrozenSemiabelianAction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct BigOperators

namespace DotTwoMerel
noncomputable section

theorem semiabelian_projection_isIso_of_frozen_endomorphisms
    {S : Scheme.{0}} {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    (κ : Spec (CommRingCat.of F) ⟶ S) [IsIntegralHom κ]
    {X B : Over S} [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom]
    (J : ∀ T : Over S, AddCommGroup (T ⟶ X))
    (hn : ∀ (T U : Over S) (a : T ⟶ U) (x y : U ⟶ X),
      a ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (a ≫ x) (a ≫ y))
    (g : ℕ) (hg : 0 < g) (hx : topologicalKrullDim X.left = g)
    (hs : ¬ MerelTower.SubWitness J (Over.mk κ) g)
    (h : ∀ j : ℕ, (∃ P : Fin j → NaturalAdditivePointFamily (Over.mk κ) X J,
      ∀ c : Fin j → ℤ, (∀ T : Over S, ∀ (p : T ⟶ Over.mk κ) (x : T ⟶ X), let _ := J T
        (∑ i, c i • (P i).1.1 T p x) = 0) → ∀ i, c i = 0) ↔ j ≤ 2 * g)
    {k : Type} [Field k] {G : CommGrp (Over (Spec (CommRingCat.of k)))}
    (E : SemiabelianExtension G) {r : ℕ} (e : E.torus ≅ GroupSchemes.splitTorus k r)
    (eSR : ↥(naturalAdditiveEndSubring (B := B) J hn) ≃+*
        ↥(naturalAdditiveEndSubring (B := Over.mk κ) J hn))
    (a : ↥(naturalAdditiveEndSubring (B := B) J hn) → (G ⟶ G))
    (hone : a 1 = 𝟙 G) (hmul : ∀ x y, a (x * y) = a y ≫ a x)
    (hadd : ∀ x y, a (x + y) = pointwiseTorusProduct (a x) (a y))
    (hdim : topologicalKrullDim G.X.left ≤ (g : WithBot ℕ∞)) :
    IsIso E.projection.hom.hom.hom.left := by
  let M := ↥(naturalAdditiveEndSubring (B := Over.mk κ) J hn)
  obtain ⟨hr, _⟩ := naturalEndRing_rationalRank_of_frozen_tests J hn (2 * g) h
  have hrc : Module.rank ℤ M = ((2*g : ℕ) : Cardinal) :=
    (TensorProduct.isBaseChange ℤ M ℚ).rank_eq.symm.trans hr
  let _ : CharZero M := charZero_of_pos_integer_rank (by rw [hrc]; exact_mod_cast (by omega : 0 < 2*g))
  let _ : IsDomain M := naturalEndRing_domain_of_official_cancel κ J hn g hx hs
  exact semiabelian_projection_isIso_of_descended_rank E e eSR a hone hmul hadd hg hr hdim

end
end DotTwoMerel

end Src_DotTwoFrozenSemiabelianAction

section Src_DotTwoKernelReciprocalFromPowerImageDraft

open AlgebraicGeometry CategoryTheory Polynomial
open scoped TensorProduct CategoryTheory.MonObj
namespace DotTwoMerel.FrobeniusReciprocalPolynomialDraft
open NativePowerBaseChangeDraft

theorem exists_kernel_reciprocal_charpoly_of_power_image
    {k L : Type} [Field k] [Fintype k] [Field L] [Algebra k L] [IsAlgClosure k L]
    {P H : CommGrp (Over (Spec (CommRingCat.of k)))}
    [IsProper P.X.hom] [Smooth P.X.hom] [GeometricallyConnected P.X.hom]
    (a : H ⟶ P) (i : P ⟶ H) [IsClosedImmersion i.hom.hom.hom.left]
    (p ℓ m : ℕ) [CharP k p] [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    (hf : a ≫ i = nativePower H (p ^ m))
    (d : ℕ) (hdim : topologicalKrullDim P.X.left = d) (y : P.X.left)
    (σ : L →ₐ[k] L) (hσ : ∀ x : L, σ x = x ^ Fintype.card k)
    {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V] [Module.Finite ℚ_[ℓ] V]
    (U A : Module.End ℚ_[ℓ] V) (hA : U.ker ≤ U.ker.comap A)
    (e : ↥U.ker ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ (Additive (finiteFieldTestObj k L ⟶ H.X)))
    (he : e.toLinearMap.comp (A.restrict (p := U.ker) (q := U.ker) (fun _ hx => hA hx)) =
      ((TateModule.map ℓ (finiteFieldCoeffPointAction H σ)).baseChange ℚ_[ℓ]).comp e.toLinearMap) :
    let A₀ : Module.End ℚ_[ℓ] ↥U.ker := A.restrict (p := U.ker) (q := U.ker) (fun _ hx => hA hx)
    Module.finrank ℚ_[ℓ] ↥U.ker = 2 * d ∧ A₀.det = (Fintype.card k : ℚ_[ℓ]) ^ d ∧
      ∃ (Q : ℤ[X]) (c : Fin d → ℚ), Q.Monic ∧
        Q.map (Int.castRingHom ℚ) = MerelFD.linePoly (Fintype.card k : ℚ) c ∧
        A₀.charpoly = Q.map (Int.castRingHom ℚ_[ℓ]) := by
  intro A₀
  let T := ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ (Additive (finiteFieldTestObj k L ⟶ H.X))
  let B : Module.End ℚ_[ℓ] T := (TateModule.map ℓ (finiteFieldCoeffPointAction H σ)).baseChange ℚ_[ℓ]
  obtain ⟨Q, c, b, hm, hline, hQ⟩ := exists_finiteProperPowerImage_reciprocal_charpoly a i p ℓ m hpℓ hf d hdim y σ hσ
  let bT : Module.Basis (Fin (2 * d)) ℚ_[ℓ] T := b
  letI : Module.Free ℚ_[ℓ] T := Module.Free.of_basis bT
  letI : Module.Finite ℚ_[ℓ] T := Module.Finite.of_basis bT
  let eT : ↥U.ker ≃ₗ[ℚ_[ℓ]] T := e
  letI : Module.Free ℚ_[ℓ] ↥U.ker := Module.Free.of_basis (bT.map eT.symm)
  have hConj : e.conj A₀ = B := by
    apply LinearMap.ext
    intro x
    have h := LinearMap.congr_fun he (e.symm x)
    change e (A₀ (e.symm x)) = B (e (e.symm x)) at h
    exact h.trans (congrArg B (e.apply_symm_apply x))
  have hDetEq : A₀.det = B.det :=
    (LinearMap.det_conj A₀ e).symm.trans (congrArg (fun f : Module.End ℚ_[ℓ] T => f.det) hConj)
  have hDetB : B.det = (Fintype.card k : ℚ_[ℓ]) ^ d :=
    (finiteProperPowerImage_det_rank a i p ℓ m hpℓ hf d hdim y σ hσ).1
  have hRank : Module.finrank ℚ_[ℓ] ↥U.ker = 2 * d :=
    e.finrank_eq.trans ((Module.finrank_eq_card_basis bT).trans (Fintype.card_fin _))
  have hChar : A₀.charpoly = B.charpoly :=
    (LinearEquiv.charpoly_conj e A₀).symm.trans (congrArg (fun f : Module.End ℚ_[ℓ] T => f.charpoly) hConj)
  have hCharB : B.charpoly = (Q.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ_[ℓ]) :=
    (LinearMap.charpoly_toMatrix B bT).symm.trans hQ
  refine ⟨hRank, hDetEq.trans hDetB, Q, c, hm, hline, ?_⟩
  rw [hChar, hCharB, Polynomial.map_map]
  rw [RingHom.ext_int ((algebraMap ℚ ℚ_[ℓ]).comp (Int.castRingHom ℚ)) (Int.castRingHom ℚ_[ℓ])]
end DotTwoMerel.FrobeniusReciprocalPolynomialDraft

end Src_DotTwoKernelReciprocalFromPowerImageDraft

section Src_DotTwoNeronGoodCriterion

section

namespace NeronModelInfra.ReductionCriterion.Properness

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace ProperTransfer

theorem geometricallyConnected_of_iso_comp {X Y S : Scheme.{u}} (e : X ⟶ Y) [IsIso e] (f : Y ⟶ S)
    [GeometricallyConnected f] : GeometricallyConnected (e ≫ f) := by
  have : MorphismProperty.RespectsIso
      (@GeometricallyConnected : MorphismProperty Scheme.{u}) := by
    rw [GeometricallyConnected.eq_geometrically, geometrically_eq_universally]
    exact MorphismProperty.universally_respectsIso _
  exact (MorphismProperty.cancel_left_of_respectsIso
    (@GeometricallyConnected : MorphismProperty Scheme.{u}) e f).mpr ‹_›

theorem geometricallyConnected_of_comp_iso {X Y S : Scheme.{u}} (e : X ⟶ Y) [IsIso e] (f : Y ⟶ S)
    {h : X ⟶ S} (hh : e ≫ f = h) [GeometricallyConnected h] : GeometricallyConnected f := by
  have : f = inv e ≫ h := by rw [← hh, IsIso.inv_hom_id_assoc]
  rw [this]
  exact geometricallyConnected_of_iso_comp _ _

theorem connectedSpace_pullback_comp {X S : Scheme.{u}} (f : X ⟶ S) {k K' : Type u} [Field k]
  [Field K']
    (ι : Spec (CommRingCat.of k) ⟶ S) (y' : Spec (CommRingCat.of K') ⟶ Spec (CommRingCat.of k))
    [GeometricallyConnected (pullback.snd f ι)] : ConnectedSpace ↥(pullback f (y' ≫ ι)) := by
  have h : ConnectedSpace ↥(pullback (pullback.snd f ι) y') :=
    pullback_of_geometrically (GeometricallyConnected.geometrically_connectedSpace (f :=
      pullback.snd f ι))
      K' y'
  exact ((pullbackLeftPullbackSndIso f ι y').hom.homeomorph.connectedSpace_iff).mp h

section DVR

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

theorem exists_eq_comp_or (K' : Type u) [Field K'] (φ : R →+* K') :
    (∃ ψ : K →+* K', φ = ψ.comp (algebraMap R K)) ∨
      ∃ ψ : IsLocalRing.ResidueField R →+* K', φ = ψ.comp (IsLocalRing.residue R) := by
  by_cases hinj : Function.Injective φ
  · left
    refine ⟨IsFractionRing.lift hinj, ?_⟩
    ext x
    exact (IsFractionRing.lift_algebraMap hinj x).symm
  · right
    have : IsLocalHom φ := by
      constructor
      intro a ha
      by_contra hna
      have hker : RingHom.ker φ ≠ ⊥ := by
        intro h
        exact hinj ((RingHom.injective_iff_ker_eq_bot φ).mpr h)
      have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
      have hmax : (RingHom.ker φ).IsMaximal := Ideal.IsPrime.isMaximal inferInstance hker
      have hle : IsLocalRing.maximalIdeal R = RingHom.ker φ :=
        (IsLocalRing.eq_maximalIdeal hmax).symm
      have ha' : a ∈ RingHom.ker φ := hle ▸ (IsLocalRing.mem_maximalIdeal a).mpr hna
      rw [RingHom.mem_ker] at ha'
      exact ha.ne_zero ha'
    refine ⟨IsLocalRing.ResidueField.lift φ, ?_⟩
    exact (IsLocalRing.ResidueField.lift_comp_residue φ).symm

theorem geometricallyConnected_of_fibres {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [GeometricallyConnected (pullback.snd f (specGenericFibreInclusion R K))]
    [GeometricallyConnected (pullback.snd f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue
      R))))] :
    GeometricallyConnected f := by
  rw [geometricallyConnected_iff, geometrically_iff_of_isClosedUnderIsomorphisms]
  intro K' _ y
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  rcases exists_eq_comp_or K K' φ.hom with ⟨ψ, hψ⟩ | ⟨ψ, hψ⟩
  · have hy : Spec.map φ = Spec.map (CommRingCat.ofHom ψ) ≫ specGenericFibreInclusion R K := by
      rw [specGenericFibreInclusion_eq, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hψ]
      rfl
    rw [hy]
    exact connectedSpace_pullback_comp f _ _
  · have hy : Spec.map φ =
        Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hψ]
      rfl
    rw [hy]
    exact connectedSpace_pullback_comp f _ _

theorem specGeneric_ne_specClosed (x : Spec (CommRingCat.of K))
    (y : Spec (CommRingCat.of (IsLocalRing.ResidueField R))) :
    (specGenericFibreInclusion R K) x ≠
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) y := by
  intro h
  let x' : PrimeSpectrum K := x
  let y' : PrimeSpectrum (IsLocalRing.ResidueField R) := y
  have he : PrimeSpectrum.comap (algebraMap R K) x' =
      PrimeSpectrum.comap (IsLocalRing.residue R) y' := h
  have hx : x'.asIdeal = ⊥ := by
    have : x'.asIdeal.IsPrime := x'.isPrime
    exact Ideal.eq_bot_of_prime x'.asIdeal
  have hy : y'.asIdeal = ⊥ := by
    have : y'.asIdeal.IsPrime := y'.isPrime
    exact Ideal.eq_bot_of_prime y'.asIdeal
  have h' := congrArg PrimeSpectrum.asIdeal he
  rw [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal, hx, hy,
    Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K),
    ← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue] at h'
  exact IsDiscreteValuationRing.not_isField R
    (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h'.symm)

end DVR

theorem geometricallyConnected_of_connectedSpace {k : Type u} [Field k] {G : Scheme.{u}}
    (f : G ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) : GeometricallyConnected f := by
  obtain ⟨G₀, i₀, L₀, hopen, _, _, _, hgc, hrange, _⟩ :=
    L.exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent k
  have hsurj : Surjective i₀ := ⟨by
    rw [← Set.range_eq_univ, hrange]
    exact PreconnectedSpace.connectedComponent_eq_univ _⟩
  let _ : IsIso i₀ := (isIso_iff_isOpenImmersion_and_surjective i₀).mpr ⟨hopen, hsurj⟩
  exact geometricallyConnected_of_comp_iso i₀ f rfl

theorem connectedSpace_of_bundle {K : Type u} [Field K] {X : Scheme.{u}}
    {q : X ⟶ Spec (CommRingCat.of K)} (hX : AbelianSchemePropertyBundle K q) : ConnectedSpace X := by
  let _ : Subsingleton ↥(Spec (CommRingCat.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  let p : ↥(Spec (CommRingCat.of K)) := IsLocalRing.closedPoint K
  have hc := hX.connectedFibres p
  have huniv : q.base ⁻¹' {p} = Set.univ := Set.eq_univ_of_forall fun a => Subsingleton.elim _ _
  rw [huniv] at hc
  exact connectedSpace_iff_univ.mpr hc

end ProperTransfer

end NeronModelInfra.ReductionCriterion.Properness

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open GoodReductionJacobian

universe u

open NeronModelInfra.ReductionCriterion.Properness.ProperTransfer in
theorem abelianSchemeAndGeometricallyConnected_of_neronModel_of_proper_fibres
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB : RelativeGroupLaw R g)
    (hN : NeronModelPropertyBundle R K g)
    (hBK : AbelianSchemePropertyBundle K (pullback.snd g (specGenericFibreInclusion R K)))
    (hproper : ∀ (G₀ : Scheme.{u})
        (i : G₀ ⟶ pullback g (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))
        [IsOpenImmersion i],
        Set.range i =
          connectedComponent
            (((LB.baseChange (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))).one
                (𝟙 (Spec (CommRingCat.of (IsLocalRing.ResidueField R))))).1
              (IsLocalRing.closedPoint (IsLocalRing.ResidueField R))) →
        IsProper (i ≫ pullback.snd g (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))) :
    AbelianSchemePropertyBundle R g ∧ GeometricallyConnected g := by
  classical
  have : Smooth g := hN.smooth
  have : IsSeparated g := hN.separated
  have : LocallyOfFiniteType g := hN.locallyOfFiniteType
  have : QuasiCompact g := hN.quasiCompact
  have : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian g
  set k : Type u := IsLocalRing.ResidueField R with hk
  set ι : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) with hι
  have : IsClosedImmersion ι :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  set ιK := specGenericFibreInclusion R K with hιK
  obtain ⟨U, iU, LU, hopenU, hrangeU, hpreU, hcomplU, -, -⟩ :=
    exists_isOpenImmersion_preimage_range_eq_connectedComponent_of_isClosedImmersion
      LB ι
  have : IsOpenImmersion iU := hopenU
  let j : pullback (iU ≫ g) ι ⟶ pullback g ι :=
    pullback.map (iU ≫ g) ι g ι iU (𝟙 _) (𝟙 _) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hj_snd : j ≫ pullback.snd g ι = pullback.snd (iU ≫ g) ι := by
    simp only [j, pullback.map, pullback.lift_snd, Category.comp_id]
  have hrange_j : Set.range j =
      connectedComponent (((LB.baseChange ι).one (𝟙 (Spec (CommRingCat.of k)))).1
        (IsLocalRing.closedPoint k)) := by
    rw [Scheme.Pullback.range_map, ← hpreU]
    simp only [Scheme.Hom.id_base, TopCat.coe_id, Set.range_id, Set.preimage_univ,
      Set.inter_univ]
  have : IsProper (pullback.snd (iU ≫ g) ι) := by
    rw [← hj_snd]; exact hproper _ j hrange_j
  have : GeometricallyConnected (pullback.snd (iU ≫ g) ι) := by
    obtain ⟨G₀, i₀, L₀, hopen₀, -, -, -, hgc₀, hrange₀, -⟩ :=
      exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent
        k (LB.baseChange ι)
    have : IsOpenImmersion i₀ := hopen₀
    have : GeometricallyConnected (i₀ ≫ pullback.snd g ι) := hgc₀
    let e := IsOpenImmersion.isoOfRangeEq j i₀ (hrange_j.trans hrange₀.symm)
    have he : e.hom ≫ (i₀ ≫ pullback.snd g ι) = pullback.snd (iU ≫ g) ι := by
      rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, hj_snd]
    rw [← he]
    exact geometricallyConnected_of_iso_comp _ _
  have : ConnectedSpace ↥(pullback g ιK) := connectedSpace_of_bundle hBK
  have : GeometricallyConnected (pullback.snd g ιK) :=
    geometricallyConnected_of_connectedSpace _ (LB.baseChange ιK)
  let jK : pullback (iU ≫ g) ιK ⟶ pullback g ιK :=
    pullback.map (iU ≫ g) ιK g ιK iU (𝟙 _) (𝟙 _) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hjK_snd : jK ≫ pullback.snd g ιK = pullback.snd (iU ≫ g) ιK := by
    simp only [jK, pullback.map, pullback.lift_snd, Category.comp_id]
  have hjK_surj : Function.Surjective jK := by
    rw [← Set.range_eq_univ, Scheme.Pullback.range_map, Set.eq_univ_iff_forall]
    intro z
    refine ⟨?_, ⟨_, rfl⟩⟩
    change pullback.fst g ιK z ∈ Set.range iU
    apply hcomplU
    rintro ⟨w, hw⟩
    have h1 : g (pullback.fst g ι w) = ι (pullback.snd g ι w) := by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    have h2 : g (pullback.fst g ιK z) = ιK (pullback.snd g ιK z) := by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    rw [hw, h2] at h1
    exact specGeneric_ne_specClosed K _ _ h1
  have : GeometricallyConnected (pullback.snd (iU ≫ g) ιK) := by
    have : Epi jK.base := (TopCat.epi_iff_surjective _).mpr hjK_surj
    have : IsIso jK := IsOpenImmersion.isIso jK
    rw [← hjK_snd]
    exact geometricallyConnected_of_iso_comp _ _
  have : GeometricallyConnected (iU ≫ g) := geometricallyConnected_of_fibres K (iU ≫ g)
  have : IsProper (iU ≫ g) :=
    AlgebraicGeometry.isProper_of_isProper_pullback_snd_of_geometricallyConnected_of_isLocalRing
      (iU ≫ g)
      (LU.one (𝟙 _)).1 (LU.one (𝟙 _)).2 ι
  have hU : AbelianSchemePropertyBundle R (iU ≫ g) :=
    { smooth := inferInstance
      proper := inferInstance
      connectedFibres := fun s => (iU ≫ g).isConnected_preimage_singleton s
      hasGroupLaw := ⟨LU⟩ }
  have : PreconnectedSpace ↥(pullback g (specGenericFibreInclusion R K)) := inferInstance
  obtain ⟨hi, hAB⟩ := (open NeronModelInfra.NeronModelPropertyBundle in
    isIso_and_abelianSchemePropertyBundle_of_isOpenImmersion K hN iU rfl hU)
  let _ : IsIso iU := hi
  exact ⟨hAB, geometricallyConnected_of_comp_iso iU g rfl⟩

end GoodReductionJacobian.RelativeGroupLaw
end

end Src_DotTwoNeronGoodCriterion

section Src_DotTwoNeronPort185

private noncomputable local instance s5KaehlerPresheafModule {A : Type*} [CommRing A]
    {X : AlgebraicGeometry.Scheme} (f : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of A))
    (U : X.Opens) :
    Module (X.presheaf.obj (Opposite.op U)) (f.kaehlerPresheaf.obj (Opposite.op U)) :=
  AlgebraicGeometry.Scheme.Hom.kaehlerPresheafModule f U

section

namespace AbelianVarieties.NOSProofs.PointwiseTopForms

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra
  GoodReductionJacobian

universe u

namespace AffinePoints

theorem exists_affineOpen_le {X : Scheme.{u}} (O : X.Opens) (x : X) (hx : x ∈ O) :
    ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ O := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWO⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx O.2
  exact ⟨W, hW, hxW, hWO⟩

theorem fromSpec_comp_eq {K : Type u} [CommRing K] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of
  K))
    {V : X.Opens} (hV : IsAffineOpen V) :
    let _ : Algebra K Γ(X, V) := g.sectionsAlgebra V
    hV.fromSpec ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, V))) := by
  intro algV
  have h := IsAffineOpen.SpecMap_appLE_fromSpec g (isAffineOpen_top _) hV (le_top : V ≤ g ⁻¹ᵁ ⊤)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h
  change _ = Spec.map (CommRingCat.ofHom
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ g.appLE ⊤ V le_top).hom)
  rw [CommRingCat.ofHom_hom, Spec.map_comp, h]

end AffinePoints

end AbelianVarieties.NOSProofs.PointwiseTopForms

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.PointwiseTopForms.AffinePoints
open SchemeTheory.TopFormMaps.AffineCharts
  (exists_ringHom_of_mem ringHom_eq_of_specMap_comp_fromSpec)

universe u

theorem topFormMap_mul_eq_of_forall_topFormMap_appLE_mul_eq
    {K : Type u} [Field K] {G : Scheme.{u}} (g : G ⟶ Spec (CommRingCat.of K))
    [Smooth g] (LG : RelativeGroupLaw K g) (d : ℕ) [SmoothOfRelativeDimension d g]
    (ω : Γ(g.topDifferentials d, ⊤))
    (hω : ∀ (V U' U'' : G.Opens) (_ : IsAffineOpen V) (_ : IsAffineOpen U')
        (_ : IsAffineOpen U'') (W : (pullback g g).Opens) (_ : IsAffineOpen W)
        (hWV : W ≤ pullback.fst g g ⁻¹ᵁ V) (hWU' : W ≤ pullback.snd g g ⁻¹ᵁ U')
        (hWU'' : W ≤ (LG.mul (pullback.fst g g ≫ g) ⟨pullback.fst g g, rfl⟩
            ⟨pullback.snd g g, pullback.condition.symm⟩).1 ⁻¹ᵁ U''),
        let _ : Algebra K Γ(G, V) := g.sectionsAlgebra V
        let _ : Algebra K Γ(G, U') := g.sectionsAlgebra U'
        let _ : Algebra K Γ(G, U'') := g.sectionsAlgebra U''
        let _ : Algebra K Γ(pullback g g, W) := (pullback.fst g g ≫ g).sectionsAlgebra W
        let : Algebra Γ(G, V) Γ(pullback g g, W) := ((pullback.fst g g).appLE V W hWV).hom.toAlgebra
        let : Algebra Γ(G, U') Γ(pullback g g, W) := ((pullback.snd g g).appLE U' W
          hWU').hom.toAlgebra
        let : Algebra Γ(G, U'') Γ(pullback g g, W) :=
          ((LG.mul (pullback.fst g g ≫ g) ⟨pullback.fst g g, rfl⟩
            ⟨pullback.snd g g, pullback.condition.symm⟩).1.appLE U'' W hWU'').hom.toAlgebra
        ∀ [IsScalarTower K Γ(G, V) Γ(pullback g g, W)] [IsScalarTower K Γ(G, U') Γ(pullback g g, W)]
          [IsScalarTower K Γ(G, U'') Γ(pullback g g, W)],
        ∀ (ω' : ⋀[Γ(G, U')]^d (g.kaehlerPresheaf.obj (op U')))
          (ω'' : ⋀[Γ(G, U'')]^d (g.kaehlerPresheaf.obj (op U''))),
          g.topToSections d U' ω' = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          g.topToSections d U'' ω'' = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          TopFormOrder.topFormMap K Γ(G, V) Γ(G, U'') Γ(pullback g g, W) d ω'' =
            TopFormOrder.topFormMap K Γ(G, V) Γ(G, U') Γ(pullback g g, W) d ω') :
    ∀ (L F : Type u) [Field L] [Field F] [Algebra K L] [Algebra L F] [Algebra K F] [IsScalarTower K
      L F]
        (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K L))) g)
        (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K F))) g)
        (U' U'' : G.Opens) (hU' : IsAffineOpen U') (hU'' : IsAffineOpen U'')
        [Algebra Γ(G, U') F] [Algebra Γ(G, U'') F],
        let _ : Algebra K Γ(G, U') := g.sectionsAlgebra U'
        let _ : Algebra K Γ(G, U'') := g.sectionsAlgebra U''
        ∀ [IsScalarTower K Γ(G, U') F] [IsScalarTower K Γ(G, U'') F],
        Spec.map (CommRingCat.ofHom (algebraMap Γ(G, U') F)) ≫ hU'.fromSpec = x.1 →
        Spec.map (CommRingCat.ofHom (algebraMap Γ(G, U'') F)) ≫ hU''.fromSpec =
          (LG.mul (Spec.map (CommRingCat.ofHom (algebraMap K F)))
            ⟨Spec.map (CommRingCat.ofHom (algebraMap L F)) ≫ a.1, by
              rw [Category.assoc, a.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
                ← IsScalarTower.algebraMap_eq]⟩ x).1 →
        ∀ (ω' : ⋀[Γ(G, U')]^d (g.kaehlerPresheaf.obj (op U')))
          (ω'' : ⋀[Γ(G, U'')]^d (g.kaehlerPresheaf.obj (op U''))),
          g.topToSections d U' ω' = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          g.topToSections d U'' ω'' = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          TopFormOrder.topFormMap K L Γ(G, U'') F d ω'' = TopFormOrder.topFormMap K L Γ(G, U') F d
            ω' := by
  intro L F _ _ _ _ _ _ a x U' U'' hU' hU'' algU'F algU''F
    algKU' algKU'' _ _ hx hax ω' ω'' hω' hω''
  classical
  let ptF : Spec (CommRingCat.of F) := IsLocalRing.closedPoint F
  let ptL : Spec (CommRingCat.of L) := IsLocalRing.closedPoint L
  let m : pullback g g ⟶ G := (LG.mul (pullback.fst g g ≫ g) ⟨pullback.fst g g, rfl⟩
    ⟨pullback.snd g g, pullback.condition.symm⟩).1
  have hm : m = (LG.mul (pullback.fst g g ≫ g) ⟨pullback.fst g g, rfl⟩
    ⟨pullback.snd g g, pullback.condition.symm⟩).1 := rfl
  have hmg : m ≫ g = pullback.fst g g ≫ g :=
    (LG.mul (pullback.fst g g ≫ g) ⟨pullback.fst g g, rfl⟩ ⟨pullback.snd g g,
      pullback.condition.symm⟩).2
  obtain ⟨V, hV, haV, -⟩ := exists_affineOpen_le (⊤ : G.Opens) (a.1.base ptL) trivial
  let algKV : Algebra K Γ(G, V) := g.sectionsAlgebra V
  obtain ⟨ρ, hρ⟩ := exists_ringHom_of_mem hV a.1 haV
  let algVL : Algebra Γ(G, V) L := ρ.toAlgebra
  let algVF : Algebra Γ(G, V) F := ((algebraMap L F).comp ρ).toAlgebra
  have towerVLF : IsScalarTower Γ(G, V) L F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have towerKVL : IsScalarTower K Γ(G, V) L := by
    refine IsScalarTower.of_algebraMap_eq fun k => ?_
    have h1 : Spec.map (CommRingCat.ofHom ((algebraMap Γ(G, V) L).comp (algebraMap K Γ(G, V)))) =
        Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, ← fromSpec_comp_eq g hV, ← Category.assoc]
      change (Spec.map (CommRingCat.ofHom ρ) ≫ hV.fromSpec) ≫ g = _
      rw [hρ, a.2]
    have h2 := congrArg (fun f => f.hom k) (Spec.map_injective h1)
    exact h2.symm
  let aF : Spec (CommRingCat.of F) ⟶ G := Spec.map (CommRingCat.ofHom (algebraMap L F)) ≫ a.1
  have haF : aF = Spec.map (CommRingCat.ofHom (algebraMap L F)) ≫ a.1 := rfl
  have haFg : aF ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K F)) := by
    rw [haF, Category.assoc, a.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ←
      IsScalarTower.algebraMap_eq]
  let z : Spec (CommRingCat.of F) ⟶ pullback g g := pullback.lift aF x.1 (by rw [haFg, x.2])
  have hz : z = pullback.lift aF x.1 (by rw [haFg, x.2]) := rfl
  have hzg : z ≫ (pullback.fst g g ≫ g) = Spec.map (CommRingCat.ofHom (algebraMap K F)) := by
    rw [← Category.assoc, hz, pullback.lift_fst, haFg]
  have hzm : z ≫ m = (LG.mul (Spec.map (CommRingCat.ofHom (algebraMap K F))) ⟨aF, haFg⟩ x).1 := by
    have key := congrArg Subtype.val (LG.mul_natural (pullback.fst g g ≫ g) _ z hzg
      ⟨pullback.fst g g, rfl⟩ ⟨pullback.snd g g, pullback.condition.symm⟩)
    rw [schemeHomOverComp_coe] at key
    have h1 : schemeHomOverComp z hzg ⟨pullback.fst g g, rfl⟩ =
        (⟨aF, haFg⟩ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K F))) g) :=
      Subtype.ext (by rw [schemeHomOverComp_coe, hz, pullback.lift_fst])
    have h2 : schemeHomOverComp z hzg ⟨pullback.snd g g, pullback.condition.symm⟩ = x :=
      Subtype.ext (by rw [schemeHomOverComp_coe, hz, pullback.lift_snd])
    rw [h1, h2] at key
    rw [← hm] at key
    exact key
  have hcp : (Spec.map (CommRingCat.ofHom (algebraMap L F))).base ptF =
      ptL := Subsingleton.elim _ _
  let O : (pullback g g).Opens := (pullback.fst g g ⁻¹ᵁ V ⊓ pullback.snd g g ⁻¹ᵁ U') ⊓ m ⁻¹ᵁ U''
  have hzO : z.base ptF ∈ O := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change (z ≫ pullback.fst g g).base ptF ∈ V
      rw [hz, pullback.lift_fst, haF, Scheme.Hom.comp_base, TopCat.comp_app, hcp]
      exact haV
    · change (z ≫ pullback.snd g g).base ptF ∈ U'
      rw [hz, pullback.lift_snd, ← hx, Scheme.Hom.comp_base, TopCat.comp_app, ← SetLike.mem_coe,
        ← IsAffineOpen.range_fromSpec hU']
      exact ⟨_, rfl⟩
    · change (z ≫ m).base ptF ∈ U''
      rw [hzm, ← hax, Scheme.Hom.comp_base, TopCat.comp_app, ← SetLike.mem_coe, ←
        IsAffineOpen.range_fromSpec hU'']
      exact ⟨_, rfl⟩
  obtain ⟨W, hW, hzW, hWO⟩ := exists_affineOpen_le O _ hzO
  have hWV : W ≤ pullback.fst g g ⁻¹ᵁ V := hWO.trans (inf_le_left.trans inf_le_left)
  have hWU' : W ≤ pullback.snd g g ⁻¹ᵁ U' := hWO.trans (inf_le_left.trans inf_le_right)
  have hWU'' : W ≤ m ⁻¹ᵁ U'' := hWO.trans inf_le_right
  obtain ⟨ζ, hζ⟩ := exists_ringHom_of_mem hW z hzW
  let algKW : Algebra K Γ(pullback g g, W) := (pullback.fst g g ≫ g).sectionsAlgebra W
  let algVW : Algebra Γ(G, V) Γ(pullback g g, W) := ((pullback.fst g g).appLE V W hWV).hom.toAlgebra
  let algU'W : Algebra Γ(G, U') Γ(pullback g g, W) := ((pullback.snd g g).appLE U' W
    hWU').hom.toAlgebra
  let algU''W : Algebra Γ(G, U'') Γ(pullback g g, W) := (m.appLE U'' W hWU'').hom.toAlgebra
  let algWF : Algebra Γ(pullback g g, W) F := ζ.toAlgebra
  have towerKVW : IsScalarTower K Γ(G, V) Γ(pullback g g, W) :=
    AbelianVarieties.NOSProofs.InvariantTopForms.SectionTowers.of_comp_eq
      (pullback.fst g g) g (pullback.fst g g ≫ g) rfl V W hWV
  have towerKUW : IsScalarTower K Γ(G, U') Γ(pullback g g, W) :=
    AbelianVarieties.NOSProofs.InvariantTopForms.SectionTowers.of_comp_eq
      (pullback.snd g g) g (pullback.fst g g ≫ g) pullback.condition.symm U' W hWU'
  have towerKU2W : IsScalarTower K Γ(G, U'') Γ(pullback g g, W) :=
    AbelianVarieties.NOSProofs.InvariantTopForms.SectionTowers.of_comp_eq
      m g (pullback.fst g g ≫ g) hmg U'' W hWU''
  have towerVWF : IsScalarTower Γ(G, V) Γ(pullback g g, W) F := by
    refine IsScalarTower.of_algebraMap_eq fun v => ?_
    have : ζ.comp ((pullback.fst g g).appLE V W hWV).hom = (algebraMap L F).comp ρ := by
      apply ringHom_eq_of_specMap_comp_fromSpec hV
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, CommRingCat.ofHom_hom,
        IsAffineOpen.SpecMap_appLE_fromSpec _ hV hW hWV, ← Category.assoc, hζ, hz,
          pullback.lift_fst,
        CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hρ]
    exact (congrArg (fun φ => φ v) this).symm
  have towerUWF : IsScalarTower Γ(G, U') Γ(pullback g g, W) F := by
    refine IsScalarTower.of_algebraMap_eq fun v => ?_
    have : ζ.comp ((pullback.snd g g).appLE U' W hWU').hom = algebraMap Γ(G, U') F := by
      apply ringHom_eq_of_specMap_comp_fromSpec hU'
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, CommRingCat.ofHom_hom,
        IsAffineOpen.SpecMap_appLE_fromSpec _ hU' hW hWU', ← Category.assoc, hζ, hz,
          pullback.lift_snd, hx]
    exact (congrArg (fun φ => φ v) this).symm
  have towerU2WF : IsScalarTower Γ(G, U'') Γ(pullback g g, W) F := by
    refine IsScalarTower.of_algebraMap_eq fun v => ?_
    have : ζ.comp (m.appLE U'' W hWU'').hom = algebraMap Γ(G, U'') F := by
      apply ringHom_eq_of_specMap_comp_fromSpec hU''
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, CommRingCat.ofHom_hom,
        IsAffineOpen.SpecMap_appLE_fromSpec _ hU'' hW hWU'', ← Category.assoc, hζ, hzm, hax]
    exact (congrArg (fun φ => φ v) this).symm
  have E := hω V U' U'' hV hU' hU'' W hW hWV hWU' hWU'' ω' ω'' hω' hω''
  have E' := congrArg (TopFormOrder.topFormMap Γ(G, V) L Γ(pullback g g, W) F d) E
  have A1 : TopFormOrder.topFormMap Γ(G, V) L Γ(pullback g g, W) F d
      (TopFormOrder.topFormMap K Γ(G, V) Γ(G, U'') Γ(pullback g g, W) d ω'') =
      TopFormOrder.topFormMap K L Γ(G, U'') F d ω'' :=
    @NeronModelInfra.TopFormOrder.topFormMap_topFormMap K Γ(G, V) L Γ(G, U'')
      Γ(pullback g g, W) F _ _ _ _ _ _ algKV algVL _ towerKVL algKU'' algVW _
      algU''W algWF algU''F towerU2WF algKW towerKU2W towerKVW
      algVF towerVWF towerVLF _ _ _ d ω''
  have A2 : TopFormOrder.topFormMap Γ(G, V) L Γ(pullback g g, W) F d
      (TopFormOrder.topFormMap K Γ(G, V) Γ(G, U') Γ(pullback g g, W) d ω') =
      TopFormOrder.topFormMap K L Γ(G, U') F d ω' :=
    @NeronModelInfra.TopFormOrder.topFormMap_topFormMap K Γ(G, V) L Γ(G, U')
      Γ(pullback g g, W) F _ _ _ _ _ _ algKV algVL _ towerKVL algKU' algVW _
      algU'W algWF algU'F towerUWF algKW towerKUW towerKVW
      algVF towerVWF towerVLF _ _ _ d ω'
  exact A1.symm.trans (E'.trans A2)

end GoodReductionJacobian.RelativeGroupLaw
end

section

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra
  GoodReductionJacobian

universe u

theorem exists_isFrameOn_topDifferentials_forall_topFormMap_mul_eq
    {K : Type u} [Field K] {G : Scheme.{u}} (g : G ⟶ Spec (CommRingCat.of K))
    [Smooth g] (LG : RelativeGroupLaw K g) (d : ℕ) [SmoothOfRelativeDimension d g] :
    ∃ ω : Γ(g.topDifferentials d, ⊤), Scheme.Modules.IsFrameOn ω ⊤ ∧
      ∀ (L F : Type u) [Field L] [Field F] [Algebra K L] [Algebra L F] [Algebra K F] [IsScalarTower
        K L F]
        (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K L))) g)
        (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K F))) g)
        (U' U'' : G.Opens) (hU' : IsAffineOpen U') (hU'' : IsAffineOpen U'')
        [Algebra Γ(G, U') F] [Algebra Γ(G, U'') F],
        let _ : Algebra K Γ(G, U') := g.sectionsAlgebra U'
        let _ : Algebra K Γ(G, U'') := g.sectionsAlgebra U''
        ∀ [IsScalarTower K Γ(G, U') F] [IsScalarTower K Γ(G, U'') F],
        Spec.map (CommRingCat.ofHom (algebraMap Γ(G, U') F)) ≫ hU'.fromSpec = x.1 →
        Spec.map (CommRingCat.ofHom (algebraMap Γ(G, U'') F)) ≫ hU''.fromSpec =
          (LG.mul (Spec.map (CommRingCat.ofHom (algebraMap K F)))
            ⟨Spec.map (CommRingCat.ofHom (algebraMap L F)) ≫ a.1, by
              rw [Category.assoc, a.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
                ← IsScalarTower.algebraMap_eq]⟩ x).1 →
        ∀ (ω' : ⋀[Γ(G, U')]^d (g.kaehlerPresheaf.obj (op U')))
          (ω'' : ⋀[Γ(G, U'')]^d (g.kaehlerPresheaf.obj (op U''))),
          g.topToSections d U' ω' = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          g.topToSections d U'' ω'' = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          TopFormOrder.topFormMap K L Γ(G, U'') F d ω'' = TopFormOrder.topFormMap K L Γ(G, U') F d
            ω' := by
  obtain ⟨ω, hfr, hω⟩ :=
    exists_isFrameOn_topDifferentials_forall_topFormMap_appLE_mul_eq g LG d
  exact ⟨ω, hfr,
    topFormMap_mul_eq_of_forall_topFormMap_appLE_mul_eq g LG d ω hω⟩

end GoodReductionJacobian.RelativeGroupLaw
end

end Src_DotTwoNeronPort185

section Src_DotTwoNeronPort284

section

namespace AbelianVarieties.NOSProofs.GenericFibreCompletion

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

namespace ChartCompletion

section Main

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R))
    (q : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsOpenImmersion q.1]

noncomputable def F : WidePushoutShape Bool ⥤ Scheme.{u} :=
  WidePushoutShape.wideSpan (pullback f (specGenericFibreInclusion R K))
    (fun b : Bool => bif b then Y else XK)
    (fun b => match b with
      | true => pullback.fst f (specGenericFibreInclusion R K)
      | false => q.1)

scoped instance F_map_isOpenImmersion : ∀ {i j : WidePushoutShape Bool} (a : i ⟶ j),
    IsOpenImmersion ((F K gK f q).map a) := by
  rintro i j ⟨⟩
  · exact inferInstanceAs (IsOpenImmersion (𝟙 _))
  · rename_i b
    cases b
    · exact inferInstanceAs (IsOpenImmersion q.1)
    · exact inferInstanceAs (IsOpenImmersion (pullback.fst f (specGenericFibreInclusion R K)))

noncomputable def Y' : Scheme.{u} := colimit (F K gK f q)

noncomputable def j : Y ⟶ Y' K gK f q := colimit.ι (F K gK f q) (some true)

noncomputable def jX : XK ⟶ Y' K gK f q := colimit.ι (F K gK f q) (some false)

noncomputable def j0 : pullback f (specGenericFibreInclusion R K) ⟶ Y' K gK f q :=
    colimit.ι (F K gK f q) none

scoped instance : IsOpenImmersion (j K gK f q) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (F K gK f q) (some true)))
scoped instance : IsOpenImmersion (jX K gK f q) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (F K gK f q) (some false)))

theorem fst_j : pullback.fst f (specGenericFibreInclusion R K) ≫ j K gK f q = j0 K gK f q :=
  colimit.w (F K gK f q) (WidePushoutShape.Hom.init true)

theorem q_jX : q.1 ≫ jX K gK f q = j0 K gK f q :=
  colimit.w (F K gK f q) (WidePushoutShape.Hom.init false)

noncomputable def f' : Y' K gK f q ⟶ Spec (CommRingCat.of R) :=
  colimit.desc (F K gK f q)
    (WidePushoutShape.mkCocone
      (pullback.fst f (specGenericFibreInclusion R K) ≫ f)
      (fun b => match b with
        | true => f
        | false => gK ≫ specGenericFibreInclusion R K)
      (by
        rintro ⟨⟩
        · change q.1 ≫ gK ≫ specGenericFibreInclusion R K = pullback.fst f _ ≫ f
          rw [← Category.assoc, q.2, pullback.condition]
        · rfl))

theorem j_f' : j K gK f q ≫ f' K gK f q = f :=
  colimit.ι_desc _ _

theorem jX_f' : jX K gK f q ≫ f' K gK f q = gK ≫ specGenericFibreInclusion R K :=
  colimit.ι_desc _ _

theorem cover (y : ↥(Y' K gK f q)) :
    y ∈ Set.range (j K gK f q).base ∨ y ∈ Set.range (jX K gK f q).base := by
  obtain ⟨i, x, hx⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (F K gK f q) y
  rcases i with _ | _ | _
  · change ↥(pullback f (specGenericFibreInclusion R K) : Scheme.{u}) at x
    left
    refine ⟨(pullback.fst f (specGenericFibreInclusion R K)).base x, ?_⟩
    rw [← Scheme.Hom.comp_apply]
    rw [fst_j]; exact hx
  · right; exact ⟨x, hx⟩
  · left; exact ⟨x, hx⟩


theorem j0_f' : j0 K gK f q ≫ f' K gK f q = pullback.fst f (specGenericFibreInclusion R K) ≫ f := by
  rw [← fst_j, Category.assoc, j_f']

theorem closedPoint_not_mem_range : IsLocalRing.closedPoint R ∉ Set.range
    (specGenericFibreInclusion R K).base := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [range_specGenericFibreInclusion_eq_basicOpen R K hϖ]
  intro h
  have h' : ϖ ∉ (IsLocalRing.closedPoint R).asIdeal := (PrimeSpectrum.mem_basicOpen ϖ _).mp h
  exact h' ((IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit)

theorem lft [LocallyOfFiniteType gK] [LocallyOfFiniteType f] : LocallyOfFiniteType
    (f' K gK f q) := by
  have sourceLocal (P : MorphismProperty Scheme.{u})
      (Q : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop)
      [HasRingHomProperty P Q] : IsZariskiLocalAtSource P := inferInstance
  have : IsZariskiLocalAtSource @LocallyOfFiniteType.{u} := sourceLocal _ RingHom.FiniteType
  let C : (Y' K gK f q).OpenCover := Scheme.IsLocallyDirected.openCover (F K gK f q)
  apply IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType.{u}) C
  rintro (_ | _ | _)
  · change LocallyOfFiniteType (j0 K gK f q ≫ f' K gK f q)
    rw [j0_f']; infer_instance
  · change LocallyOfFiniteType (jX K gK f q ≫ f' K gK f q)
    rw [jX_f']; infer_instance
  · change LocallyOfFiniteType (j K gK f q ≫ f' K gK f q)
    rw [j_f']; infer_instance

theorem smooth (hgK : Smooth gK) (hf : Smooth f) : Smooth (f' K gK f q) := by
  have sourceLocal (P : MorphismProperty Scheme.{u})
      (Q : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop)
      [HasRingHomProperty P Q] : IsZariskiLocalAtSource P := inferInstance
  have : IsZariskiLocalAtSource @Smooth.{u} := sourceLocal _ RingHom.Smooth
  let C : (Y' K gK f q).OpenCover := Scheme.IsLocallyDirected.openCover (F K gK f q)
  apply IsZariskiLocalAtSource.of_openCover (P := @Smooth.{u}) C
  rintro (_ | _ | _)
  · change Smooth (j0 K gK f q ≫ f' K gK f q)
    rw [j0_f']; infer_instance
  · change Smooth (jX K gK f q ≫ f' K gK f q)
    rw [jX_f']; infer_instance
  · change Smooth (j K gK f q ≫ f' K gK f q)
    rw [j_f']; infer_instance

theorem qc [QuasiCompact gK] [QuasiCompact f] : QuasiCompact (f' K gK f q) := by
  have : CompactSpace ↥Y := QuasiCompact.compactSpace_of_compactSpace f
  have : CompactSpace ↥XK := QuasiCompact.compactSpace_of_compactSpace gK
  have : CompactSpace ↥(Y' K gK f q) := by
    constructor
    have h : Set.range (j K gK f q).base ∪ Set.range (jX K gK f q).base = Set.univ :=
      Set.eq_univ_of_forall fun y => cover K gK f q y
    rw [← h]
    exact (isCompact_range (j K gK f q).base.hom.continuous).union
      (isCompact_range (jX K gK f q).base.hom.continuous)
  infer_instance

theorem special (y : ↥(Y' K gK f q)) (hy : (f' K gK f q).base y = IsLocalRing.closedPoint R) :
    y ∈ Set.range (j K gK f q).base := by
  rcases cover K gK f q y with h | ⟨x, hx⟩
  · exact h
  · exfalso
    apply closedPoint_not_mem_range (R := R) K
    refine ⟨gK.base x, ?_⟩
    rw [← hy, ← hx, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, jX_f']

noncomputable def eInv : XK ⟶ pullback (f' K gK f q) (specGenericFibreInclusion R K) :=
  pullback.lift (jX K gK f q) gK (jX_f' K gK f q)

theorem eInv_fst : eInv K gK f q ≫ pullback.fst (f' K gK f q) (specGenericFibreInclusion R K) = jX K gK f q :=
    pullback.lift_fst _ _ _
theorem eInv_snd : eInv K gK f q ≫ pullback.snd (f' K gK f q) (specGenericFibreInclusion R K) = gK := pullback.lift_snd _ _ _

scoped instance : IsOpenImmersion (eInv K gK f q) := by
  have : IsOpenImmersion (eInv K gK f q ≫ pullback.fst (f' K gK f q) (specGenericFibreInclusion R K)) := by
    rw [eInv_fst]; infer_instance
  exact IsOpenImmersion.of_comp _ (pullback.fst (f' K gK f q) (specGenericFibreInclusion R K))

theorem eInv_surjective : Function.Surjective (eInv K gK f q).base := by
  intro z
  have key : ∀ x : ↥XK, (jX K gK f q).base x = (pullback.fst (f' K gK f q) (specGenericFibreInclusion R K)).base z →
      ∃ x' : ↥XK, (eInv K gK f q).base x' = z := by
    intro x hx
    refine ⟨x, (pullback.fst (f' K gK f q) (specGenericFibreInclusion R K)).isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, eInv_fst]
    exact hx
  rcases cover K gK f q ((pullback.fst (f' K gK f q) (specGenericFibreInclusion R K)).base z) with ⟨y, hy⟩ | ⟨x, hx⟩
  · have hyK : y ∈ Set.range (pullback.fst f (specGenericFibreInclusion R K)).base := by
      rw [Scheme.Pullback.range_fst]
      refine ⟨(pullback.snd (f' K gK f q) (specGenericFibreInclusion R K)).base z, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply, ← hy,
        ← Scheme.Hom.comp_apply, j_f']
    obtain ⟨w, rfl⟩ := hyK
    apply key (q.1.base w)
    rw [← hy, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, q_jX, fst_j]
  · exact key x hx

scoped instance : IsIso (eInv K gK f q) :=
  (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, ⟨eInv_surjective K gK f q⟩⟩

noncomputable def e : SchemeHomOver (pullback.snd (f' K gK f q) (specGenericFibreInclusion R K)) gK :=
  ⟨inv (eInv K gK f q), by rw [IsIso.inv_comp_eq, eInv_snd]⟩

scoped instance : IsIso (e K gK f q).1 := inferInstanceAs (IsIso (inv (eInv K gK f q)))

theorem comp_e :
    schemeHomOverComp (genericFibreRestrict R K (f' K gK f q) f ⟨j K gK f q,
        j_f' K gK f q⟩) (e K gK f q) = q := by
  apply Subtype.ext
  rw [schemeHomOverComp_coe]
  change (genericFibreRestrict R K (f' K gK f q) f ⟨j K gK f q,
      j_f' K gK f q⟩).1 ≫ inv (eInv K gK f q) = q.1
  rw [IsIso.comp_inv_eq]
  apply pullback.hom_ext
  · rw [Category.assoc, eInv_fst, q_jX, ← fst_j]
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, eInv_snd, q.2]
    exact pullback.lift_snd _ _ _

theorem isPullback : IsPullback (pullback.fst f (specGenericFibreInclusion R K)) q.1 (j K gK f q) (jX K gK f q) := by
  have hw : pullback.fst f (specGenericFibreInclusion R K) ≫ j K gK f q = q.1 ≫ jX K gK f q := by rw [fst_j, q_jX]
  let s : pullback f (specGenericFibreInclusion R K) ⟶ pullback (j K gK f q) (jX K gK f q) :=
      pullback.lift (pullback.fst f (specGenericFibreInclusion R K)) q.1 hw
  have hr : pullback.fst (j K gK f q) (jX K gK f q) ≫ f =
      (pullback.snd (j K gK f q) (jX K gK f q) ≫ gK) ≫ (specGenericFibreInclusion R K) := by
    rw [Category.assoc, ← jX_f' K gK f q, ← Category.assoc, ← pullback.condition,
        Category.assoc, j_f']
  let r : pullback (j K gK f q) (jX K gK f q) ⟶ pullback f (specGenericFibreInclusion R K) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ gK) hr
  have hrq : r ≫ q.1 = pullback.snd (j K gK f q) (jX K gK f q) := by
    rw [← cancel_mono (jX K gK f q), Category.assoc, q_jX, ← fst_j, ← Category.assoc,
        pullback.lift_fst,
      pullback.condition]
  have hsr : s ≫ r = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
        Category.id_comp, q.2]
  have hrs : r ≫ s = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, hrq]
  have : IsIso s := ⟨⟨r, hsr, hrs⟩⟩
  exact IsPullback.of_iso_pullback ⟨hw⟩ (asIso s) (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [IsOpenImmersion q.1] in
theorem graph_isClosedImmersion [IsSeparated gK] (w : pullback.fst f (specGenericFibreInclusion R K) ≫ f = q.1 ≫ gK ≫ (specGenericFibreInclusion R K)) :
    IsClosedImmersion (pullback.lift (pullback.fst f (specGenericFibreInclusion R K)) q.1 w : pullback f (specGenericFibreInclusion R K) ⟶ pullback f (gK ≫
        (specGenericFibreInclusion R K))) := by
  let Γ : pullback f (specGenericFibreInclusion R K) ⟶ pullback (q.1 ≫ gK) gK := pullback.lift (𝟙 _) q.1 (Category.id_comp _)
  have hΓ : IsClosedImmersion Γ := inferInstance
  let c : pullback (q.1 ≫ gK) gK ≅ pullback (pullback.snd f (specGenericFibreInclusion R K)) gK := pullback.congrHom q.2 rfl
  let G : pullback (pullback.snd f (specGenericFibreInclusion R K)) gK ≅ pullback f (gK ≫ (specGenericFibreInclusion R K)) :=
      pullbackLeftPullbackSndIso f (specGenericFibreInclusion R K) gK
  have heq : pullback.lift (pullback.fst f (specGenericFibreInclusion R K)) q.1 w = Γ ≫ c.hom ≫ G.hom := by
    apply pullback.hom_ext
    · simp only [Γ, c, G, Category.assoc, pullback.lift_fst, pullbackLeftPullbackSndIso_hom_fst,
        pullback.congrHom_hom, pullback.lift_fst_assoc, Category.comp_id, Category.id_comp]
    · simp only [Γ, c, G, Category.assoc, pullback.lift_snd, pullbackLeftPullbackSndIso_hom_snd,
        pullback.congrHom_hom, Category.comp_id]
  rw [heq]
  infer_instance

theorem sep [IsSeparated gK] [IsSeparated f] : IsSeparated (f' K gK f q) :=
  AbelianVarieties.NOSProofs.Reduction_Support_Schemes_IsSeparatedOfIsOpenImmersionOfIsPullbackOfIsClosedImmersionLift.AlgebraicGeometry.isSeparated_of_isOpenImmersion_of_isPullback_of_isClosedImmersion_lift
    (f' K gK f q) (j K gK f q) (jX K gK f q) (Set.eq_univ_of_forall fun y => cover K gK f q y)
    f (gK ≫ (specGenericFibreInclusion R K)) (j_f' K gK f q) (jX_f' K gK f q)
    (pullback.fst f (specGenericFibreInclusion R K)) q.1 (isPullback K gK f q) (graph_isClosedImmersion K gK f q _)

end Main

end ChartCompletion

end AbelianVarieties.NOSProofs.GenericFibreCompletion

namespace NeronModelInfra

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AbelianVarieties.NOSProofs.GenericFibreCompletion.ChartCompletion

theorem exists_isOpenImmersion_model_isIso_genericFibre_of_isOpenImmersion_chart
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (q : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsOpenImmersion q.1] :
    ∃ (Y' : Scheme.{u}) (f' : Y' ⟶ Spec (CommRingCat.of R)) (j : Y ⟶ Y') (hj : j ≫ f' = f)
      (e : SchemeHomOver (pullback.snd f' (specGenericFibreInclusion R K)) gK),
      IsOpenImmersion j ∧ IsSeparated f' ∧ LocallyOfFiniteType f' ∧ QuasiCompact f' ∧ IsIso e.1 ∧
      (∀ y' : Y', f'.base y' = IsLocalRing.closedPoint R → y' ∈ Set.range j.base) ∧
      schemeHomOverComp (genericFibreRestrict R K f' f ⟨j, hj⟩) e = q ∧
      (Smooth gK → Smooth f → Smooth f') := by
  refine ⟨Y' K gK f q, f' K gK f q, j K gK f q, j_f' K gK f q, e K gK f q, inferInstance,
      sep K gK f q,
    lft K gK f q, qc K gK f q, inferInstance, special K gK f q, comp_e K gK f q,
        fun h₁ h₂ => smooth K gK f q h₁ h₂⟩

end NeronModelInfra
end

section

namespace AbelianVarieties.NOSProofs.BoundedModelFamilies

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra

universe u

namespace BoundedModels

open SchemeTheory.Properness.ValuativeBounds.AlgebraicGeometry
open SchemeTheory.Properness.ValuativeBounds.AlgebraicGeometry.ProperBounded
  (evalHom ofHom_evalHom evalHom_apply eq_specMap_evalHom_comp_fromSpec top_le_preimage_of_mem)

open scoped nonZeroDivisors

section Algebra

variable {R : Type u} [CommRing R] [IsDomain R]
variable {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
variable {A : Type u} [CommRing A] [Algebra K A] [Algebra R A] [IsScalarTower R K A]

def model (s : Set A) (c : R) : Subalgebra R A :=
  Algebra.adjoin R ((fun g => algebraMap R A c * g) '' s)

omit [IsDomain R] in
theorem model_fg {s : Set A} (hs : s.Finite) (c : R) : (model s c).FG :=
  Subalgebra.fg_def.mpr ⟨_, hs.image _, rfl⟩

omit [IsDomain R] in
theorem finiteType_model {s : Set A} (hs : s.Finite) (c : R) : Algebra.FiniteType R (model s c) :=
  (Subalgebra.fg_iff_finiteType _).mp (model_fg hs c)

omit [IsDomain R] in
theorem mul_mem_model {s : Set A} (c : R) {g : A} (hg : g ∈ s) : algebraMap R A c * g ∈ model s c :=
  Algebra.subset_adjoin ⟨g, hg, rfl⟩

omit [IsDomain R] [IsFractionRing R K] in
theorem algebraMap_isUnit_of_ne_zero [FaithfulSMul R K] {r : R} (hr : r ≠ 0) : IsUnit
    (algebraMap R A r) := by
  rw [IsScalarTower.algebraMap_apply R K A]
  exact ((FaithfulSMul.algebraMap_injective R K).ne_iff' (map_zero _) |>.mpr hr).isUnit.map _

theorem exists_mul_mem_model {s : Set A} (hs : Algebra.adjoin K s = ⊤) {c : R} (hc : c ≠ 0)
    (z : A) :
    ∃ r : R, r ≠ 0 ∧ algebraMap R A r * z ∈ model s c := by
  have hz : z ∈ Algebra.adjoin K s := by rw [hs]; exact Algebra.mem_top
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact ⟨c, hc, mul_mem_model c hx⟩
  | algebraMap k =>
    obtain ⟨n, d, hd0, rfl⟩ := IsFractionRing.div_surjective (A := R) k
    refine ⟨d, nonZeroDivisors.ne_zero hd0, ?_⟩
    by_cases hd : algebraMap R K d = 0
    · exact absurd hd (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd0)
    · have : algebraMap R A d * algebraMap K A (algebraMap R K n / algebraMap R K d) =
        algebraMap R A n := by
        rw [IsScalarTower.algebraMap_apply R K A, IsScalarTower.algebraMap_apply R K A, ← map_mul,
          mul_div_cancel₀ _ hd]
      rw [this]
      exact Subalgebra.algebraMap_mem _ n
  | add x y _ _ hx hy =>
    obtain ⟨r, hr, hx⟩ := hx
    obtain ⟨t, ht, hy⟩ := hy
    refine ⟨r * t, mul_ne_zero hr ht, ?_⟩
    have : algebraMap R A (r * t) * (x + y) =
        algebraMap R A t * (algebraMap R A r * x) + algebraMap R A r * (algebraMap R A t * y) := by
      rw [map_mul]; ring
    rw [this]
    exact add_mem (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ t) hx)
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r) hy)
  | mul x y _ _ hx hy =>
    obtain ⟨r, hr, hx⟩ := hx
    obtain ⟨t, ht, hy⟩ := hy
    refine ⟨r * t, mul_ne_zero hr ht, ?_⟩
    have : algebraMap R A (r * t) * (x * y) = (algebraMap R A r * x) * (algebraMap R A t * y) := by
      rw [map_mul]; ring
    rw [this]
    exact Subalgebra.mul_mem _ hx hy

theorem isLocalization_model {s : Set A} (hs : Algebra.adjoin K s = ⊤) {c : R} (hc : c ≠ 0) :
    IsLocalization ((nonZeroDivisors R).map (algebraMap R (model s c))) A where
  map_units := by
    rintro ⟨_, r, hr, rfl⟩
    change IsUnit (algebraMap (model s c) A (algebraMap R (model s c) r))
    rw [← IsScalarTower.algebraMap_apply]
    exact algebraMap_isUnit_of_ne_zero (K := K) (nonZeroDivisors.ne_zero hr)
  surj := by
    intro z
    obtain ⟨r, hr, hz⟩ := exists_mul_mem_model (K := K) hs hc z
    refine ⟨⟨⟨_, hz⟩, ⟨algebraMap R (model s c) r, r, mem_nonZeroDivisors_of_ne_zero hr, rfl⟩⟩, ?_⟩
    change z * algebraMap (model s c) A (algebraMap R (model s c) r) = algebraMap R A r * z
    rw [← IsScalarTower.algebraMap_apply, mul_comm]
  exists_of_eq := by
    intro x y h
    exact ⟨1, by rw [Subtype.ext (show (x : A) = y from h)]⟩

include K in
theorem isTorsionFree_model (s : Set A) (c : R) : Module.IsTorsionFree R (model s c) := by
  have hA : Module.IsTorsionFree R A := by
    refine ⟨fun r hr => ?_⟩
    have hr0 : r ≠ 0 := by rintro rfl; exact not_isRegular_zero hr
    intro x y hxy
    have hu := algebraMap_isUnit_of_ne_zero (K := K) (A := A) hr0
    have : algebraMap R A r * x = algebraMap R A r * y := by simpa only [Algebra.smul_def] using hxy
    exact hu.mul_left_cancel this
  exact Function.Injective.moduleIsTorsionFree (model s c).val Subtype.val_injective
      (fun _ _ => rfl)

include K in
omit [IsDomain R] in
theorem flat_model [IsDedekindDomain R] (s : Set A) (c : R) : Module.Flat R (model s c) := by
  have : Module.IsTorsionFree R (model s c) := isTorsionFree_model (K := K) s c
  infer_instance

omit [IsDomain R] in
theorem exists_lift_model {s : Set A} (c : R)
    {R' K' : Type u} [CommRing R'] [CommRing K'] [Algebra R R'] [Algebra R' K'] [Algebra R K']
    [IsScalarTower R R' K'] (hinj : Function.Injective (algebraMap R' K'))
    (ψ : A →ₐ[R] K') (hψ : ∀ g ∈ s, ψ (algebraMap R A c * g) ∈ Set.range (algebraMap R' K')) :
    ∃ χ : model s c →ₐ[R] R', ∀ b : model s c, algebraMap R' K' (χ b) = ψ b := by
  let φ : R' →ₐ[R] K' := IsScalarTower.toAlgHom R R' K'
  let T : Subalgebra R K' := φ.range
  have hle : (model s c).map ψ ≤ T := by
    rw [model, AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    obtain ⟨y, hy⟩ := hψ g hg
    exact ⟨y, hy⟩
  have hmem : ∀ b : model s c, ψ b ∈ Set.range (algebraMap R' K') := by
    intro b
    obtain ⟨y, hy⟩ := hle ⟨b, b.2, rfl⟩
    exact ⟨y, hy⟩
  let e : R' ≃ₐ[R] T := AlgEquiv.ofInjective φ hinj
  let ψT : model s c →ₐ[R] T := (ψ.comp (model s c).val).codRestrict T hmem
  refine ⟨e.symm.toAlgHom.comp ψT, ?_⟩
  intro b
  exact congrArg (fun z : T => (z : K')) (e.apply_symm_apply (ψT b))

end Algebra

section Coordinates

variable {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
variable {AK : Scheme.{u}} (gK : AK ⟶ Spec (CommRingCat.of K))

def algK (V : AK.Opens) : K →+* Γ(AK, V) :=
  (gK.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom

theorem ofHom_algK (V : AK.Opens) :
    CommRingCat.ofHom (algK K gK V) = (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        gK.appLE ⊤ V le_top :=
  rfl

def Coord (_R K : Type u) [Field K] {AK : Scheme.{u}} (_gK : AK ⟶ Spec (CommRingCat.of K))
    (V : AK.Opens) : Type u :=
  Γ(AK, V)

variable (V : AK.Opens)

scoped instance : CommRing (Coord R K gK V) := inferInstanceAs (CommRing Γ(AK, V))

scoped instance : Algebra K (Coord R K gK V) := (algK K gK V).toAlgebra

scoped instance : Algebra R (Coord R K gK V) := ((algK K gK V).comp (algebraMap R K)).toAlgebra

scoped instance : IsScalarTower R K (Coord R K gK V) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem fromSpec_comp_eq {V : AK.Opens} (hV : IsAffineOpen V) :
    hV.fromSpec ≫ gK = Spec.map (CommRingCat.ofHom (algK K gK V)) :=
  ProperBounded.fromSpec_comp_eq gK hV

theorem finiteType_algK [LocallyOfFiniteType gK] {V : AK.Opens} (hV : IsAffineOpen V) :
    (algK K gK V).FiniteType := by
  have h1 : (gK.appLE ⊤ V le_top).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType gK inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨V,
        hV⟩ le_top
  exact h1.comp (RingHom.FiniteType.of_surjective _
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm.surjective)

variable {K gK}

theorem evalHom_comp_algK {L : Type u} [CommRing L] [Algebra K L] (a : Spec (CommRingCat.of L) ⟶ AK)
    (ha : a ≫ gK = Spec.map (CommRingCat.ofHom (algebraMap K L))) (V : AK.Opens) (h : ⊤ ≤ a ⁻¹ᵁ V) :
    (evalHom a V h).comp (algK K gK V) = algebraMap K L :=
  ProperBounded.evalHom_comp_algK
    gK (algebraMap K L) a ha V h

end Coordinates

section Family

variable {R : Type u} [CommRing R] [IsDomain R]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
variable {AK : Scheme.{u}} (gK : AK ⟶ Spec (CommRingCat.of K))
variable {ι : Type u} (U : ι → AK.Opens) (s : ∀ i, Finset Γ(AK, U i)) (c : R)

variable (R) in

def gens (i : ι) : Set (Coord R K gK (U i)) := ((s i : Set Γ(AK, U i)) : Set Γ(AK, U i))

omit [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K] in
variable (R) in
theorem mem_gens_iff (i : ι) (g : Γ(AK, U i)) : (g : Coord R K gK
    (U i)) ∈ gens R K gK U s i ↔ g ∈ s i :=
  Finset.mem_coe

def modelRing (i : ι) : Subalgebra R (Coord R K gK (U i)) :=
  model (A := Coord R K gK (U i)) (gens R K gK U s i) c

def memberX (i : ι) : Scheme.{u} := Spec (CommRingCat.of (modelRing K gK U s c i))

def memberStr (i : ι) : memberX K gK U s c i ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (modelRing K gK U s c i)))

def coordToMember (i : ι) : Spec Γ(AK, U i) ⟶ memberX K gK U s c i :=
  Spec.map (CommRingCat.ofHom (algebraMap (modelRing K gK U s c i) (Coord R K gK (U i))))

def coordStr (i : ι) : Spec Γ(AK, U i) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algK K gK (U i)))

variable {K gK U s c}

theorem isPullback_member (hs : ∀ i, Algebra.adjoin K (gens R K gK U s i) = ⊤)
    (hc : c ≠ 0) (i : ι) :
    IsPullback (coordToMember K gK U s c i) (coordStr K gK U i)
      (memberStr K gK U s c i) (specGenericFibreInclusion R K) := by
  have : IsLocalization ((nonZeroDivisors R).map (algebraMap R (modelRing K gK U s c i)))
      (Coord R K gK (U i)) := isLocalization_model (K := K) (hs i) hc
  have H : (algebraMap K (Coord R K gK (U i))).comp (algebraMap R K) =
      (algebraMap (modelRing K gK U s c i) (Coord R K gK (U i))).comp
        (algebraMap R (modelRing K gK U s c i)) := by
    ext r
    exact (IsScalarTower.algebraMap_apply R (modelRing K gK U s c i) (Coord R K gK (U i)) r)
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isLocalization (algebraMap R (modelRing K gK U s c i))
      (algebraMap K (Coord R K gK (U i))) H (nonZeroDivisors R))

theorem mono_coordToMember (hs : ∀ i, Algebra.adjoin K (gens R K gK U s i) = ⊤)
    (hc : c ≠ 0) (i : ι) : Mono (coordToMember K gK U s c i) := by
  have : IsLocalization ((nonZeroDivisors R).map (algebraMap R (modelRing K gK U s c i)))
      (Coord R K gK (U i)) := isLocalization_model (K := K) (hs i) hc
  have : IsPreimmersion (coordToMember K gK U s c i) :=
    IsPreimmersion.of_isLocalization (S := Coord R K gK (U i))
      ((nonZeroDivisors R).map (algebraMap R (modelRing K gK U s c i)))
  infer_instance

variable (hU : ∀ i, IsAffineOpen (U i))
variable (hs : ∀ i, Algebra.adjoin K (gens R K gK U s i) = ⊤) (hc : c ≠ 0)

def memberChart (i : ι) :
    SchemeHomOver (pullback.snd (memberStr K gK U s c i) (specGenericFibreInclusion R K)) gK :=
  ⟨(isPullback_member hs hc i).isoPullback.inv ≫ (hU i).fromSpec, by
    rw [Category.assoc, fromSpec_comp_eq K gK (hU i)]
    exact (isPullback_member hs hc i).isoPullback_inv_snd⟩

omit [IsDomain R] [IsFractionRing R K] in
theorem coordStr_eq (i : ι) : Spec.map (CommRingCat.ofHom (algK K gK (U i))) =
    coordStr K gK U i := rfl

scoped instance isOpenImmersion_memberChart (i : ι) : IsOpenImmersion
    (memberChart hU hs hc i).1 := by
  change IsOpenImmersion ((isPullback_member hs hc i).isoPullback.inv ≫ (hU i).fromSpec)
  infer_instance

def family : ModelFamily R K gK where
  ι := ι
  X := memberX K gK U s c
  str := memberStr K gK U s c
  chart := memberChart hU hs hc
  isOpenImmersion_chart := isOpenImmersion_memberChart hU hs hc

omit [IsDomain R] [IsFractionRing R K] in
theorem isAffine_memberX (i : ι) : IsAffine (memberX K gK U s c i) := by
  delta memberX; infer_instance

omit [IsDomain R] in
theorem flat_memberStr [IsDedekindDomain R] (i : ι) : Flat (memberStr K gK U s c i) := by
  have := flat_model (K := K) (A := Coord R K gK (U i)) (gens R K gK U s i) c
  delta memberStr
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.flat_algebraMap_iff.mpr this)

omit [IsDomain R] [IsFractionRing R K] in
theorem locallyOfFiniteType_memberStr (i : ι) : LocallyOfFiniteType (memberStr K gK U s c i) := by
  have := finiteType_model (A := Coord R K gK (U i)) (s := gens R K gK U s i) (s i).finite_toSet c
  delta memberStr
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr this)

theorem catchesIndexOnePoints_family [IsLocalRing R]
    (hbd : ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Algebra R V]
        (L : Type u) [Field L] [Algebra V L] [IsFractionRing V L] [Algebra R L]
            [IsScalarTower R V L]
        [Algebra K L] [IsScalarTower R K L]
        (a : Spec (CommRingCat.of L) ⟶ AK), a ≫ gK = Spec.map (CommRingCat.ofHom (algebraMap K L)) →
        ∃ (i : ι) (h : ⊤ ≤ a ⁻¹ᵁ U i), ∀ g ∈ s i,
          algebraMap R L c * (Scheme.ΓSpecIso (CommRingCat.of L)).hom (a.appLE (U i) ⊤ h g) ∈
            Set.range (algebraMap V L)) :
    (family hU hs hc).CatchesIndexOnePoints := by
  intro R' _ _ _ _ _ K' _ _ _ _ _ _ _ _ a
  obtain ⟨i, h, hg⟩ := hbd R' K' a.1 a.2
  let A := Coord R K gK (U i)
  let ψr : A →+* K' := evalHom a.1 (U i) h
  have hψK : ψr.comp (algK K gK (U i)) = algebraMap K K' := evalHom_comp_algK a.1 a.2 (U i) h
  have hψR : ∀ r : R, ψr (algebraMap R A r) = algebraMap R K' r := fun r =>
    calc ψr (algebraMap R A r) = (ψr.comp (algK K gK (U i))) (algebraMap R K r) := rfl
      _ = algebraMap K K' (algebraMap R K r) := by rw [hψK]
      _ = algebraMap R K' r := (IsScalarTower.algebraMap_apply R K K' r).symm
  let ψ : A →ₐ[R] K' := { ψr with commutes' := hψR }
  have hψ : ∀ g ∈ gens R K gK U s i, ψ (algebraMap R A c * g) ∈ Set.range (algebraMap R' K') := by
    intro g hgs
    have := hg g ((mem_gens_iff R K gK U s i g).mp hgs)
    rwa [map_mul, show ψ (algebraMap R A c) = algebraMap R K' c from hψR c]
  obtain ⟨χ, hχ⟩ := exists_lift_model c (IsFractionRing.injective R' K') ψ hψ
  have hχR : (χ.toRingHom : modelRing K gK U s c i →+* R').comp (algebraMap R
      (modelRing K gK U s c i)) =
      algebraMap R R' :=
    χ.comp_algebraMap
  let x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R')))
      (memberStr K gK U s c i) :=
    ⟨Spec.map (CommRingCat.ofHom (χ.toRingHom : modelRing K gK U s c i →+* R')), by
      change Spec.map _ ≫ Spec.map _ = _
      rw [← Spec.map_comp]
      change Spec.map (CommRingCat.ofHom (χ.toRingHom.comp (algebraMap R
        (modelRing K gK U s c i)))) = _
      exact congrArg (fun φ : R →+* R' => Spec.map (CommRingCat.ofHom φ)) hχR⟩
  refine ⟨i, x, ?_⟩
  apply Subtype.ext
  change (pointGenericFibre (K := K) (K' := K') x).1 ≫
      (isPullback_member hs hc i).isoPullback.inv ≫ (hU i).fromSpec = a.1
  rw [eq_specMap_evalHom_comp_fromSpec a.1 (hU i) h, ← Category.assoc]
  congr 1
  have : Mono (coordToMember K gK U s c i) := mono_coordToMember hs hc i
  rw [← cancel_mono (coordToMember K gK U s c i), Category.assoc,
    (isPullback_member hs hc i).isoPullback_inv_fst, pointGenericFibre_coe_comp_fst]
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext b
  exact hχ b

end Family

end BoundedModels

end
end AbelianVarieties.NOSProofs.BoundedModelFamilies

namespace NeronModelInfra

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AbelianVarieties.NOSProofs.BoundedModelFamilies.BoundedModels

theorem exists_modelFamily_finite_catchesIndexOnePoints_of_isProper
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {AK : Scheme.{u}} (gK : AK ⟶ Spec (CommRingCat.of K)) [IsProper gK] :
    ∃ M : ModelFamily R K gK, Finite M.ι ∧
      (∀ i, IsAffine (M.X i) ∧ IsSeparated (M.str i) ∧ Flat (M.str i) ∧
        LocallyOfFiniteType (M.str i) ∧ QuasiCompact (M.str i)) ∧
      M.CatchesIndexOnePoints := by
  have : CompactSpace AK := QuasiCompact.compactSpace_of_compactSpace gK
  let 𝒱 := AK.affineCover.finiteSubcover
  let U : 𝒱.I₀ → AK.Opens := fun j => (𝒱.f j).opensRange
  have hU : ∀ j, IsAffineOpen (U j) := fun j => isAffineOpen_opensRange (𝒱.f j)
  have hcov : ⨆ j, U j = ⊤ := 𝒱.iSup_opensRange
  have hgen : ∀ j, ∃ t : Finset (Coord R K gK (U j)),
      Algebra.adjoin K (t : Set (Coord R K gK (U j))) = ⊤ := by
    intro j
    have hft : Algebra.FiniteType K (Coord R K gK (U j)) := finiteType_algK K gK (hU j)
    exact hft.out
  choose s hs using hgen
  obtain ⟨c, hc, hbd⟩ :=
    SchemeTheory.Properness.ValuativeBounds.AlgebraicGeometry.exists_ne_zero_forall_exists_mul_appLE_mem_range_algebraMap_of_isProper
        (R := R) K gK U
      hcov s
  have hs' : ∀ j, Algebra.adjoin K (gens R K gK U s j) = ⊤ := fun j => hs j
  refine ⟨family hU hs' hc, ?_, ?_, catchesIndexOnePoints_family hU hs' hc hbd⟩
  · change Finite 𝒱.I₀
    infer_instance
  · intro j
    refine ⟨isAffine_memberX j, ?_, flat_memberStr j, locallyOfFiniteType_memberStr j, ?_⟩
    · change IsSeparated (Spec.map _)
      infer_instance
    · change QuasiCompact (Spec.map _)
      infer_instance

end
end NeronModelInfra
end

end Src_DotTwoNeronPort284

section Src_DotTwoTamePort089

namespace DiscreteValuationField

open ValuationTheory.DiscreteValuationField

variable {K : Type*} [Field K] (V : ValuationSubring K)
  [HenselianRing V (IsLocalRing.maximalIdeal V)]

theorem monicResidualCoprimeFactorLifting_of_henselianRing :
    MonicResidualCoprimeFactorLifting V := by
  intro f gbar hbar hf hgbar hhbar hfac hcop
  obtain ⟨g, h, hg, hh, hgh, _, _, hgmap, hhmap, _⟩ :=
    ValuationTheory.Henselian.exists_coprime_factor_lift
      (I := IsLocalRing.maximalIdeal V) f gbar hbar hf hgbar hhbar hfac hcop
  exact ⟨g, h, hg, hh, hgh, hgmap, hhmap⟩

theorem henselFactorization_of_henselianRing : HenselFactorizationProperty V :=
  henselianValuationExtension V (monicResidualCoprimeFactorLifting_of_henselianRing V)

end DiscreteValuationField

end Src_DotTwoTamePort089
