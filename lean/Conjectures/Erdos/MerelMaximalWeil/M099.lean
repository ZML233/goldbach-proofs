import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M048
import Conjectures.Erdos.MerelMaximalWeil.M055
import Conjectures.Erdos.MerelMaximalWeil.M064
import Conjectures.Erdos.MerelMaximalWeil.M079
import Conjectures.Erdos.MerelMaximalWeil.M089
import Conjectures.Erdos.MerelMaximalWeil.M093
import Conjectures.Erdos.MerelMaximalWeil.M095
import Conjectures.Erdos.MerelMaximalWeil.M096

section Src_DotTwoAffineFrobeniusSchemeDraft

open AlgebraicGeometry AlgebraicGeometry.GroupSchemes
open CategoryTheory Opposite WithConv
open scoped CategoryTheory.MonObj

namespace DotTwoMerel
noncomputable section
universe u

private abbrev affineFrobeniusSpec (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] :
    Grp (Over (Spec (CommRingCat.of k))) :=
  (hopfSpec (CommRingCat.of k)).obj (op (CommHopfAlgCat.of k H))

def affineFrobeniusCommGrp (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    [Coalgebra.IsCocomm k H] : CommGrp (Over (Spec (CommRingCat.of k))) where
  X := (affineFrobeniusSpec k H).X
  grp := (affineFrobeniusSpec k H).grp
  comm := by
    change IsCommMonObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
    infer_instance

theorem affineGroupPowerPullback_spec_hom
    (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    [Coalgebra.IsCocomm k H] (m : ℕ) :
    (((hopfSpec (CommRingCat.of k)).map
      (CommHopfAlgCat.ofHom (affineGroupPowerPullback k H m)).op).hom.hom) =
      (𝟙 (affineFrobeniusSpec k H).X) ^ m := by
  let E := Spec.mapMulEquiv (R := k) (S := H) (T := H)
  have hid : E (toConv (AlgHom.id k H)) = 𝟙 (affineFrobeniusSpec k H).X := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (RingHom.id H)) = 𝟙 _
    exact Spec.map_id _
  have hp := map_pow E (toConv (AlgHom.id k H)) m
  rw [hid] at hp
  calc
    _ = E (toConv ((toConv (BialgHom.id k H)) ^ m).ofConv.toAlgHom) := rfl
    _ = _ := by
      rw [BialgHom.toAlgHom_convPow]
      exact hp

theorem affineGroupPower_factors_through_splitTorus
    (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]
    {m r : ℕ} (j : splitTorusAlgebra k r →ₐc[k] H) (q : H →ₐc[k] splitTorusAlgebra k r)
    (hq : j.comp q = affineGroupPowerPullback k H m) :
    ∃ (a : affineFrobeniusCommGrp k H ⟶ splitTorus k r)
      (b : splitTorus k r ⟶ affineFrobeniusCommGrp k H),
      a.hom.hom.hom ≫ b.hom.hom.hom = (𝟙 (affineFrobeniusCommGrp k H).X) ^ m := by
  let F := hopfSpec (CommRingCat.of k)
  refine ⟨InducedCategory.homMk (F.map (CommHopfAlgCat.ofHom j).op),
    InducedCategory.homMk (F.map (CommHopfAlgCat.ofHom q).op), ?_⟩
  have hh : F.map (CommHopfAlgCat.ofHom (j.comp q)).op =
      F.map (CommHopfAlgCat.ofHom j).op ≫ F.map (CommHopfAlgCat.ofHom q).op := by
    rw [CommHopfAlgCat.ofHom_comp, CategoryTheory.op_comp]
    exact F.map_comp _ _
  have he' := congrArg
    (fun g : affineFrobeniusSpec k H ⟶ affineFrobeniusSpec k H => g.hom.hom) hh
  rw [hq] at he'
  change (F.map (CommHopfAlgCat.ofHom (affineGroupPowerPullback k H m)).op).hom.hom =
    (F.map (CommHopfAlgCat.ofHom j).op).hom.hom ≫
      (F.map (CommHopfAlgCat.ofHom q).op).hom.hom at he'
  exact he'.symm.trans (affineGroupPowerPullback_spec_hom k H m)

theorem splitTorus_into_proper_is_unit
    {k : Type u} [Field k] [IsAlgClosed k] (B : CommGrp (Over (Spec (CommRingCat.of k))))
    [IsProper B.X.hom] {r : ℕ} (g : splitTorus k r ⟶ B) :
    g.hom.hom.hom = 1 := by
  let T := splitTorus k r
  let : Algebra.Smooth k (splitTorusAlgebra k r) := splitTorusAlgebra_smooth k r
  let : IsReduced (splitTorusAlgebra k r) := Algebra.Smooth.isReduced_of_field (K := k)
  let : IsReduced T.X.left := inferInstanceAs (IsReduced (Spec (CommRingCat.of (splitTorusAlgebra k r))))
  have xl : LocallyOfFiniteType T.X.hom := inferInstanceAs (LocallyOfFiniteType (splitTorus k r).X.hom)
  let f : T.X ⟶ B.X := g.hom.hom.hom
  let e : T.X ⟶ B.X := 1
  let : LocallyOfFiniteType (f.left ≫ B.X.hom) := f.w.symm ▸ xl
  apply Over.OverMorphism.ext
  change f.left = e.left
  refine AlgebraicGeometry.ext_of_apply_eq B.X.hom Set.univ isOpen_univ.isLocallyClosed dense_univ ?_
    (f.w.trans e.w.symm)
  intro z _ hz
  let x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ T.X :=
    Over.homMk (pointOfClosedPoint T.X.hom z hz) (pointOfClosedPoint_comp T.X.hom z hz)
  have h : x ≫ f = x ≫ e :=
    (splitTorus_proper_terminal_point_eq_one B g x).trans (MonObj.comp_one x).symm
  let z₀ : (Spec (CommRingCat.of k)) := IsLocalRing.closedPoint k
  have h' := congrArg (fun v => v.left z₀) h
  change f.left (pointOfClosedPoint T.X.hom z hz z₀) =
    e.left (pointOfClosedPoint T.X.hom z hz z₀) at h'
  have hz' := pointOfClosedPoint_apply T.X.hom z hz z₀
  exact (congrArg f.left hz').symm.trans (h'.trans (congrArg e.left hz'))

theorem affineGroupPower_comp_proper_is_unit
    (k H : Type u) [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
    [Coalgebra.IsCocomm k H] {m r : ℕ}
    (j : splitTorusAlgebra k r →ₐc[k] H) (q : H →ₐc[k] splitTorusAlgebra k r)
    (hq : j.comp q = affineGroupPowerPullback k H m)
    (B : CommGrp (Over (Spec (CommRingCat.of k)))) [IsProper B.X.hom]
    (f : affineFrobeniusCommGrp k H ⟶ B) : f.hom.hom.hom ^ m = 1 := by
  obtain ⟨a, b, hab⟩ := affineGroupPower_factors_through_splitTorus k H j q hq
  have hb := splitTorus_into_proper_is_unit B (b ≫ f)
  change b.hom.hom.hom ≫ f.hom.hom.hom = 1 at hb
  calc
    _ = ((𝟙 (affineFrobeniusCommGrp k H).X) ^ m) ≫ f.hom.hom.hom := by
      rw [MonObj.pow_comp, Category.id_comp]
    _ = a.hom.hom.hom ≫ (b.hom.hom.hom ≫ f.hom.hom.hom) := by
      rw [← hab, Category.assoc]
    _ = 1 := by rw [hb, MonObj.comp_one]

end
end DotTwoMerel

end Src_DotTwoAffineFrobeniusSchemeDraft

section Src_DotTwoChevalleyProperPowerImageDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace DotTwoMerel.ChevalleyProperPowerImageDraft
noncomputable section
universe u

open MarkedChevalleyActionDraft NativePowerBaseChangeDraft ChevalleyNativePowerFactorDraft
open NativePowerImageGeometricRetagDraft


theorem exists_proper_power_image_of_killed_affine
    {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    (H : (CommGrp (Over (Spec (CommRingCat.of (k)))))) [Smooth H.X.hom] [IsSeparated H.X.hom] [QuasiCompact H.X.hom]
    [GeometricallyConnected H.X.hom]
    (E : ActualChevalley
      ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).mapCommGrp.obj H))
    (n : ℕ) (hn : (𝟙 E.affine.X : E.affine.X ⟶ E.affine.X) ^ n = 1) :
    ∃ (P : (CommGrp (Over (Spec (CommRingCat.of (k)))))) (a : H ⟶ P) (i : P ⟶ H),
      a ≫ i = nativePower H n ∧ IsClosedImmersion i.hom.hom.hom.left ∧
        IsProper P.X.hom ∧ Smooth P.X.hom ∧ GeometricallyConnected P.X.hom ∧
        topologicalKrullDim P.X.left ≤ topologicalKrullDim E.quotient.X.left := by
  let t := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let J := (Over.pullback t).mapCommGrp.obj H
  let _ : QuasiCompact J.X.hom := inferInstanceAs (QuasiCompact (pullback.snd H.X.hom t))
  obtain ⟨z, he, hbase, hdom⟩ := exists_geometric_power_factor J E n hn
  let b : pullback H.X.hom t ⟶ E.quotient.X.left := carrierSchemeMap E.projection
  let z' : E.quotient.X.left ⟶ (pullback H.X.hom t : Scheme.{u}) := z
  have hp : IsProper (z' ≫ pullback.snd H.X.hom t) := by
    change IsProper (z ≫ J.X.hom)
    rw [hbase]
    exact E.quotient_proper
  let _ : IsSchemeTheoreticallyDominant b := hdom
  let _ : IsProper (z' ≫ pullback.snd H.X.hom t) := hp
  let f : H ⟶ H := nativePower H n
  have hfb : f = nativePower H n := rfl
  exact exists_proper_image_of_native_geometric_power_factor (K := K) H f n hfb b z' he

end
end DotTwoMerel.ChevalleyProperPowerImageDraft

end Src_DotTwoChevalleyProperPowerImageDraft

section Src_DotTwoFiniteProperPowerImageRankDetDraft

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct CategoryTheory.MonObj

namespace DotTwoMerel

open NativePowerBaseChangeDraft NativePowerPointFactorDraft

noncomputable section

def finiteFieldPointRationalTateRank
    {k : Type} [Field k] (L : Type) [Field L] [Algebra k L]
    (H : CommGrp (Over (Spec (CommRingCat.of k)))) (ℓ : ℕ) [Fact ℓ.Prime] : ℕ := by
  let T := finiteFieldTestObj k L
  let _ : AddCommGroup (Additive (T ⟶ H.X)) := finiteFieldPointGroups H T
  exact Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ (Additive (T ⟶ H.X)))

theorem finiteProperPowerImage_det_rank
    {k L : Type} [Field k] [Fintype k] [Field L] [Algebra k L] [IsAlgClosure k L]
    {P H : CommGrp (Over (Spec (CommRingCat.of k)))}
    [IsProper P.X.hom] [Smooth P.X.hom] [GeometricallyConnected P.X.hom]
    (a : H ⟶ P) (i : P ⟶ H) [IsClosedImmersion i.hom.hom.hom.left]
    (p ℓ m : ℕ) [CharP k p] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    (hf : a ≫ i = nativePower H (p ^ m))
    (d : ℕ) (hdim : topologicalKrullDim P.X.left = d) (y : P.X.left)
    (σ : L →ₐ[k] L) (hσ : ∀ x : L, σ x = x ^ Fintype.card k) :
    finiteFieldCoeffTateDet H σ ℓ = (Fintype.card k : ℚ_[ℓ]) ^ d ∧
      finiteFieldPointRationalTateRank L H ℓ = 2 * d := by
  obtain ⟨_, hp, _⟩ := FiniteField.card k p
  have hc : ℓ.Coprime (p ^ m) := by
    simpa only [pow_one] using Nat.coprime_pow_primes 1 m (Fact.out : ℓ.Prime) hp hpℓ.symm
  have hn := (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mp hc
  let _ : Mono i.hom.hom.hom := Over.mono_of_mono_left _
  let T := finiteFieldTestObj k L
  let _ : AddCommGroup (Additive (T ⟶ H.X)) := finiteFieldPointGroups H T
  let _ : AddCommGroup (Additive (T ⟶ P.X)) := finiteFieldPointGroups P T
  let I := finiteFieldTestAdditiveMap i (L := L)
  let A := finiteFieldTestAdditiveMap a (L := L)
  have hi : Function.Injective I := finiteFieldTestAdditiveMap_injective_of_closed (L := L) i
  have hfact (x : Additive (T ⟶ H.X)) : I (A x) = p ^ m • x :=
    finiteFieldTestAdditiveMap_factor_nativePower (L := L) a i (p ^ m) hf x
  constructor
  · have he : finiteFieldCoeffTateDet H σ ℓ = finiteFieldCoeffTateDet P σ ℓ :=
      finiteFieldCoeff_det_eq_of_mul_factor i a ℓ (p ^ m) hn hfact σ
    exact he.trans (finiteFieldNativeTate_det_of_power_allDims P d hdim y σ hσ p ℓ hpℓ)
  · obtain ⟨b⟩ := FiniteNativeTateRankDraft.finiteNativeTate_nonempty_basis (L := L) P d hdim y p ℓ hpℓ
    let e := (tateEquiv_of_mul_factor I A hi (p ^ m) hn hfact (ℓ := ℓ)).baseChange
      ℤ_[ℓ] ℚ_[ℓ] _ _
    have hP : finiteFieldPointRationalTateRank L P ℓ = 2 * d :=
      (Module.finrank_eq_card_basis (b.baseChange ℚ_[ℓ])).trans (Fintype.card_fin _)
    exact e.finrank_eq.symm.trans hP

end

end DotTwoMerel

end Src_DotTwoFiniteProperPowerImageRankDetDraft

section Src_DotTwoNativeFrobeniusReciprocalCharpolyDraft

open AlgebraicGeometry CategoryTheory Polynomial
open scoped TensorProduct CategoryTheory.MonObj

namespace DotTwoMerel.FrobeniusReciprocalPolynomialDraft
noncomputable section

theorem exists_native_frobenius_reciprocal_charpoly
    {k L : Type} [Field k] [Fintype k] [Field L] [Algebra k L] [IsAlgClosure k L]
    (B : CommGrp (Over (Spec (CommRingCat.of k))))
    [IsProper B.X.hom] [Smooth B.X.hom] [GeometricallyConnected B.X.hom]
    (g : ℕ) (hdim : topologicalKrullDim B.X.left = g) (y : B.X.left)
    (σ : L →ₐ[k] L) (hσ : ∀ z : L, σ z = z ^ Fintype.card k)
    (p ℓ : ℕ) [CharP k p] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ) :
    let _ : AddCommGroup (Additive (finiteFieldTestObj k L ⟶ B.X)) :=
      finiteFieldPointGroups B (finiteFieldTestObj k L)
    let V := ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ (Additive (finiteFieldTestObj k L ⟶ B.X))
    let f := (TateModule.map ℓ (finiteFieldCoeffPointAction (k := k) (L := L) B σ)).baseChange ℚ_[ℓ]
    ∃ (P : ℤ[X]) (c : Fin g → ℚ) (b : Module.Basis (Fin (2 * g)) ℚ_[ℓ] V),
      P.Monic ∧ P.map (Int.castRingHom ℚ) = MerelFD.linePoly (Fintype.card k : ℚ) c ∧
      (LinearMap.toMatrix b b f).charpoly = (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ_[ℓ]) := by
  classical
  intro _ V f
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · obtain ⟨b₀⟩ := FiniteNativeTateRankDraft.finiteNativeTate_nonempty_basis (L := L) B 0 hdim y p ℓ hpℓ
    let b := b₀.baseChange ℚ_[ℓ]
    refine ⟨1, Fin.elim0, b, monic_one, by simp [MerelFD.linePoly], ?_⟩
    have hz : LinearMap.toMatrix b b f = (0 : Matrix (Fin (2 * 0)) (Fin (2 * 0)) ℚ_[ℓ]) := by
      ext i j
      exact Fin.elim0 i
    exact (congrArg (fun M : Matrix (Fin (2 * 0)) (Fin (2 * 0)) ℚ_[ℓ] => M.charpoly) hz).trans
      (by simp [Matrix.charpoly_zero])
  · obtain ⟨F, hF, hFall⟩ := exists_finiteFieldFrobeniusOnPoints B.X
    let _ : AddCommGroup (B.X ⟶ B.X) := finiteFieldPointGroups B B.X
    let _ : AddCommGroup (MerelFD.testObj k ⟶ B.X) := finiteFieldPointGroups B (MerelFD.testObj k)
    let _ : AddCommGroup (Additive (finiteFieldTestObj k (AlgebraicClosure k) ⟶ B.X)) :=
      finiteFieldPointGroups B (finiteFieldTestObj k (AlgebraicClosure k))
    let _ : AddCommGroup (Additive (finiteFieldTestObj k L ⟶ B.X)) :=
      finiteFieldPointGroups B (finiteFieldTestObj k L)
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
      change I.hom ≫ (a x).toMul = (b (Additive.ofMul (I.hom ≫ x.toMul))).toMul
      have hax : (a x).toMul = x.toMul ≫ F := ha x.toMul
      have hbx : (b (Additive.ofMul (I.hom ≫ x.toMul))).toMul =
          (I.hom ≫ x.toMul) ≫ F := hb (I.hom ≫ x.toMul)
      exact (congrArg (fun t => I.hom ≫ t) hax).trans
        ((Category.assoc I.hom x.toMul F).symm.trans hbx.symm)
    obtain ⟨P, hm, _, hPe, _, u, hu, hBasis, hM, _⟩ :=
      DotTwoActualFrobeniusDet.exists_actual_frobenius_det (finiteFieldPointGroups B)
        (finiteFieldIsAV B) hg hdim F hF y p ℓ hpℓ
    obtain ⟨b₀⟩ := hBasis
    obtain ⟨c, hc⟩ := exists_descended_linePoly_of_degree_evaluations
      (finiteFieldPointGroups B) (finiteFieldIsAV B) hdim F hF y P (fun n hn => hPe n hn y)
    have hua : u = a := by
      apply AddMonoidHom.ext
      intro x
      have hx := hu 1 x
      rw [pow_one (End.of F), pow_one u] at hx
      exact hx.symm.trans (ha x).symm
    let A := TateModule.map ℓ
      (M := Additive (finiteFieldTestObj k (AlgebraicClosure k) ⟶ B.X))
      (N := Additive (finiteFieldTestObj k (AlgebraicClosure k) ⟶ B.X)) a
    let D := TateModule.map ℓ (M := Additive (finiteFieldTestObj k L ⟶ B.X))
      (N := Additive (finiteFieldTestObj k L ⟶ B.X)) b
    let T := TateModule.congr ℓ
      (M := Additive (finiteFieldTestObj k (AlgebraicClosure k) ⟶ B.X))
      (N := Additive (finiteFieldTestObj k L ⟶ B.X)) E
    have hT : T.toLinearMap.comp A = D.comp T.toLinearMap := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext n
      exact hE ((x : ℕ → Additive (finiteFieldTestObj k (AlgebraicClosure k) ⟶ B.X)) n)
    let T' := T.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _
    let A' := A.baseChange ℚ_[ℓ]
    let D' := D.baseChange ℚ_[ℓ]
    have hT' : T'.toLinearMap.comp A' = D'.comp T'.toLinearMap := by
      simpa only [T', A', D', LinearMap.baseChange_comp, LinearEquiv.coe_baseChange] using
        congrArg (LinearMap.baseChange ℚ_[ℓ]) hT
    let bN : Module.Basis (Fin (2 * g)) ℤ_[ℓ]
        (TateModule ℓ (Additive (finiteFieldTestObj k (AlgebraicClosure k) ⟶ B.X))) := b₀
    let bA := Algebra.TensorProduct.basis ℚ_[ℓ] bN
    let bD := bA.map T'
    have hApoly : (LinearMap.toMatrix bA bA A').charpoly =
        (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ_[ℓ]) := by
      have ht := LinearMap.toMatrix_baseChange ℚ_[ℓ] A bN bN
      let J (w : AddMonoid.End (Additive (finiteFieldTestObj k (AlgebraicClosure k) ⟶ B.X))) :=
        LinearMap.toMatrix bN bN (TateModule.map ℓ
          (M := Additive (finiteFieldTestObj k (AlgebraicClosure k) ⟶ B.X))
          (N := Additive (finiteFieldTestObj k (AlgebraicClosure k) ⟶ B.X)) w)
      have hu' : LinearMap.toMatrix bN bN A = DotTwoTateCharpoly.endMatrix b₀ u :=
        congrArg J (show a = u from hua.symm)
      exact (congrArg Matrix.charpoly ht).trans
        ((congrArg (fun M : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ_[ℓ] =>
          (M.map (algebraMap ℤ_[ℓ] ℚ_[ℓ])).charpoly) hu').trans (hM b₀))
    have hconj : T'.symm.toLinearMap.comp (D'.comp T'.toLinearMap) = A' := by
      apply LinearMap.ext
      intro x
      have hx := LinearMap.congr_fun hT' x
      change T' (A' x) = D' (T' x) at hx
      change T'.symm (D' (T' x)) = A' x
      rw [← hx, T'.symm_apply_apply]
    refine ⟨P, c, bD, hm, hc, ?_⟩
    have ht : LinearMap.toMatrix bD bD D' =
        LinearMap.toMatrix bA bA (T'.symm.toLinearMap.comp (D'.comp T'.toLinearMap)) := rfl
    exact (congrArg Matrix.charpoly (ht.trans (congrArg (LinearMap.toMatrix bA bA) hconj))).trans hApoly

end
end DotTwoMerel.FrobeniusReciprocalPolynomialDraft

end Src_DotTwoNativeFrobeniusReciprocalCharpolyDraft

section Src_DotTwoNativePowerImageRankContradictionDraft

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace DotTwoMerel.NativePowerImageRankContradictionDraft
noncomputable section

open FiniteNativeTateRankDraft NativePowerBaseChangeDraft NativePowerPointFactorDraft
open TatePowerImageRankDraft

theorem no_strict_proper_native_power_image_of_full_specialization
    {k L A : Type} [Field k] [Fintype k] [Field L] [Algebra k L] [IsAlgClosure k L]
    [AddCommGroup A] {H P : CommGrp (Over (Spec (CommRingCat.of k)))}
    [IsProper P.X.hom] [Smooth P.X.hom] [GeometricallyConnected P.X.hom]
    (p ℓ m : ℕ) [CharP k p] [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    (a : H ⟶ P) (i : P ⟶ H) [IsClosedImmersion i.hom.hom.hom.left]
    (hf : a ≫ i = nativePower H (p ^ m))
    (e : TateModule ℓ A ≃ₗ[ℤ_[ℓ]] TateModule ℓ (Additive (finiteFieldTestObj k L ⟶ H.X)))
    {g d : ℕ} (bA : Module.Basis (Fin (2 * g)) ℤ_[ℓ] (TateModule ℓ A))
    (hdim : topologicalKrullDim P.X.left = d) (hd : d < g) (y : P.X.left) : False := by
  obtain ⟨bP⟩ := finiteNativeTate_nonempty_basis (L := L) P d hdim y p ℓ hpℓ
  exact no_smaller_proper_p_power_image_of_full_specialization hpℓ e
    (finiteFieldTestAdditiveMap i (L := L)) (finiteFieldTestAdditiveMap a (L := L))
    (finiteFieldTestAdditiveMap_injective_of_closed (L := L) i) m
    (finiteFieldTestAdditiveMap_factor_nativePower (L := L) a i (p ^ m) hf) bA bP hd

end
end DotTwoMerel.NativePowerImageRankContradictionDraft

end Src_DotTwoNativePowerImageRankContradictionDraft

section Src_DotTwoNativeResidueTateIdentityBridgeDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra
open scoped CategoryTheory.MonObj

namespace DotTwoMerel

universe u

noncomputable section

def relativeTestPoints_nativeFibreAddEquiv
    {R k : Type u} [CommRing R] [Field k]
    (A : CommGrp (Over (Spec (CommRingCat.of R))))
    (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)) :
    RelativeTestPoints (relativeGroupLawOfBundledCommGrp A)
      (relativeGroupLawOfBundledCommGrp_comm A) b ≃+
      nativeAdditiveFieldPoints ((Over.pullback b).mapCommGrp.obj A) := by
  let L := relativeGroupLawOfBundledCommGrp A
  let hc : L.IsCommutative := relativeGroupLawOfBundledCommGrp_comm A
  let J : Over (Spec (CommRingCat.of k)) := Over.mk (𝟙 _)
  letI : Group (SchemeHomOver b A.X.hom) := L.pointGroup b
  letI : AddCommGroup (J ⟶ Over.mk (pullback.snd A.X.hom b)) :=
    overFibreAddCommGroup L hc b J
  let e₁ := fibreTerminalAddEquiv L hc b
  let e₂ := fibreNativePointAddEquiv A b J
  exact e₁.symm.trans e₂

theorem exists_relativeTestPoints_identityTateEquiv
    {R k : Type u} [CommRing R] [Field k]
    (A : CommGrp (Over (Spec (CommRingCat.of R))))
    [LocallyOfFiniteType A.X.hom] [QuasiCompact A.X.hom]
    (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (ℓ : ℕ) [Fact ℓ.Prime] :
    let G := (Over.pullback b).mapCommGrp.obj A
    let p := relativeTestPoints_nativeFibreAddEquiv A b
    ∃ (H : CommGrp (Over (Spec (CommRingCat.of k)))) (i : H ⟶ G),
      IsOpenImmersion i.hom.hom.hom.left ∧ IsClosedImmersion i.hom.hom.hom.left ∧
      GeometricallyConnected H.X.hom ∧
      Set.range i.hom.hom.hom.left = connectedComponent (groupIdentityPoint G) ∧
      ∃ e : TateModule ℓ (nativeAdditiveFieldPoints H) ≃ₗ[ℤ_[ℓ]]
          TateModule ℓ (RelativeTestPoints (relativeGroupLawOfBundledCommGrp A)
            (relativeGroupLawOfBundledCommGrp_comm A) b),
        (TateModule.congr ℓ p).toLinearMap.comp e.toLinearMap =
          TateModule.map ℓ (nativeAdditiveFieldPointMap i) := by
  intro G p
  haveI : LocallyOfFiniteType G.X.hom := by
    change LocallyOfFiniteType (pullback.snd A.X.hom b)
    infer_instance
  haveI : QuasiCompact G.X.hom := by
    change QuasiCompact (pullback.snd A.X.hom b)
    infer_instance
  obtain ⟨H, i, ho, hc, hg, hr, a, ha⟩ := exists_nativeIdentityTateEquiv G ℓ
  let q := TateModule.congr ℓ p
  refine ⟨H, i, ho, hc, hg, hr, a.trans q.symm, ?_⟩
  apply LinearMap.ext
  intro x
  change q (q.symm (a x)) = TateModule.map ℓ (nativeAdditiveFieldPointMap i) x
  rw [q.apply_symm_apply]
  exact DFunLike.congr_fun ha x

end

end DotTwoMerel

end Src_DotTwoNativeResidueTateIdentityBridgeDraft

section Src_DotTwoNeronPort277

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace isPreconnected_preimage_closedPoint_of_isProper_of_bijective_appTop

universe u

noncomputable section

namespace SolZ1

open CategoryTheory hiding IsPreconnected
open CategoryTheory.Limits AlgebraicGeometry IsLocalRing TopologicalSpace Opposite

section Glue

variable {Y : Scheme.{u}} (U V : Y.Opens) (hcov : U ⊔ V = ⊤) (hdisj : U ⊓ V = ⊥)

include hcov hdisj in
lemma exists_section_eq_one_eq_zero :
    ∃ e : Γ(Y, ⊤), Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op e = 1 ∧
      Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op e = 0 := by
  let W : Bool → Y.Opens := fun b => cond b U V
  let sf : ∀ b : Bool, Γ(Y, W b) := fun b => Bool.rec (motive := fun b => Γ(Y, W b)) 0 1 b
  have hcover : (⊤ : Y.Opens) ≤ iSup W := by
    rw [← hcov]
    exact sup_le (le_iSup W true) (le_iSup W false)
  have hsub : ∀ b b' : Bool, b ≠ b' → Subsingleton Γ(Y, W b ⊓ W b') := by
    intro b b' hbb'
    have h0 : W b ⊓ W b' = ⊥ := by
      cases b <;> cases b'
      · exact (hbb' rfl).elim
      · exact (inf_comm V U).trans hdisj
      · exact hdisj
      · exact (hbb' rfl).elim
    exact CommRingCat.subsingleton_of_isTerminal (Y.sheaf.isTerminalOfEqEmpty h0)
  have hcompat : TopCat.Presheaf.IsCompatible Y.presheaf W sf := by
    intro b b'
    by_cases hbb' : b = b'
    · subst hbb'; rfl
    · have := hsub b b' hbb'
      exact Subsingleton.elim _ _
  obtain ⟨e, he, -⟩ := Y.sheaf.existsUnique_gluing' W ⊤ (fun b => homOfLE le_top) hcover sf hcompat
  exact ⟨e, he true, he false⟩

end Glue

section Main

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
  {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q]

abbrev ιk (A : Type u) [CommRing A] [IsLocalRing A] (k : ℕ) :
    Spec (CommRingCat.of (A ⧸ maximalIdeal A ^ k)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal A ^ k)))

abbrev Pk (k : ℕ) : Scheme.{u} := pullback q (ιk A k)

abbrev jk (k : ℕ) : Pk q k ⟶ P := pullback.fst q (ιk A k)
omit [IsNoetherianRing A] in
lemma range_ιk (k : ℕ) (hk : k ≠ 0) : Set.range (ιk A k) = {closedPoint A} := by
  have h1 : Set.range (ιk A k) =
      PrimeSpectrum.zeroLocus (RingHom.ker (Ideal.Quotient.mk (maximalIdeal A ^ k)) : Set A) := by
    rw [← range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective]
    rfl
  rw [h1, Ideal.mk_ker, PrimeSpectrum.zeroLocus_pow _ hk]
  ext p
  simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  constructor
  · intro h
    exact PrimeSpectrum.ext ((IsLocalRing.le_maximalIdeal p.2.ne_top).antisymm h)
  · rintro rfl; exact le_rfl
omit [IsNoetherianRing A] [IsProper q] in
lemma range_jk (k : ℕ) (hk : k ≠ 0) : Set.range (jk q k) = q ⁻¹' {closedPoint A} := by
  rw [Scheme.Pullback.range_fst, range_ιk k hk]

lemma basicOpen_eq_of_res {Y : Scheme.{u}} (U V : Y.Opens) (hcov : U ⊔ V = ⊤) (e : Γ(Y, ⊤))
    (heU : Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op e = 1)
    (heV : Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op e = 0) : Y.basicOpen e = U := by
  ext x
  rw [SetLike.mem_coe, SetLike.mem_coe, Scheme.mem_basicOpen_top]
  constructor
  · intro hunit
    by_contra hxU
    have hxV : x ∈ V := by
      have : x ∈ (U ⊔ V : Y.Opens) := by rw [hcov]; trivial
      exact (Opens.mem_sup.mp this).resolve_left hxU
    have hgerm : Y.presheaf.germ ⊤ x trivial e = 0 := by
      rw [← TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE (le_top : V ≤ ⊤)) x hxV, heV,
        map_zero]
    rw [hgerm] at hunit
    exact not_isUnit_zero hunit
  · intro hxU
    rw [← TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE (le_top : U ≤ ⊤)) x hxU, heU, map_one]
    exact isUnit_one

theorem main (hq : Function.Bijective q.appTop) : IsPreconnected (q ⁻¹' {closedPoint A}) :=
  by
  by_contra hnot
  simp only [IsPreconnected, not_forall, exists_prop, Set.not_nonempty_iff_eq_empty] at hnot
  obtain ⟨u, v, hu, hv, hsub, hsu, hsv, huv⟩ := hnot
  obtain ⟨c, hc⟩ := AlgebraicGeometry.exists_appTop_pullback_map_eq_appTop_pullback_fst_of_isProper
    (maximalIdeal A) q 1
  let τ : Pk q 1 ⟶ Pk q (1 + c) :=
    pullback.map q (ιk A 1) q (ιk A (1 + c)) (𝟙 P) (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_add_right 1 c)))))
      (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) (by
        rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          Ideal.Quotient.factor_comp_mk])
  have hτ : τ ≫ jk q (1 + c) = jk q 1 := by
    simp only [τ, pullback.lift_fst, Category.comp_id]
  let U' : (Pk q (1 + c)).Opens := jk q (1 + c) ⁻¹ᵁ ⟨u, hu⟩
  let V' : (Pk q (1 + c)).Opens := jk q (1 + c) ⁻¹ᵁ ⟨v, hv⟩
  have hrange := range_jk q (1 + c) (by omega)
  have hcov' : U' ⊔ V' = ⊤ := by
    apply top_le_iff.mp
    intro y _
    have hy : jk q (1 + c) y ∈ q ⁻¹' {closedPoint A} := by rw [← hrange]; exact ⟨y, rfl⟩
    rcases hsub hy with h | h
    · exact Opens.mem_sup.mpr (Or.inl h)
    · exact Opens.mem_sup.mpr (Or.inr h)
  have hdisj' : U' ⊓ V' = ⊥ := by
    apply le_bot_iff.mp
    rintro y ⟨hyu, hyv⟩
    have hy : jk q (1 + c) y ∈ q ⁻¹' {closedPoint A} := by rw [← hrange]; exact ⟨y, rfl⟩
    have : jk q (1 + c) y ∈ q ⁻¹' {closedPoint A} ∩ (u ∩ v) := ⟨hy, hyu, hyv⟩
    rw [huv] at this
    exact this
  obtain ⟨e, heU, heV⟩ := exists_section_eq_one_eq_zero U' V' hcov' hdisj'
  have hbasic : (Pk q (1 + c)).basicOpen e = U' := basicOpen_eq_of_res U' V' hcov' e heU heV
  obtain ⟨a, ha⟩ := hc e
  change τ.appTop e = (jk q 1).appTop a at ha
  have hb1 : (Pk q 1).basicOpen ((jk q 1).appTop a) = jk q 1 ⁻¹ᵁ ⟨u, hu⟩ := by
    rw [← ha, ← Scheme.preimage_basicOpen_top, hbasic]
    change (τ ≫ jk q (1 + c)) ⁻¹ᵁ ⟨u, hu⟩ = _
    rw [hτ]
  obtain ⟨b, rfl⟩ := hq.2 a
  have hrange1 := range_jk q 1 one_ne_zero
  by_cases hbu : IsUnit b
  · have htop : jk q 1 ⁻¹ᵁ ⟨u, hu⟩ = ⊤ := by
      rw [← hb1]
      exact Scheme.basicOpen_of_isUnit _ ((hbu.map q.appTop.hom).map (jk q 1).appTop.hom)
    obtain ⟨x, hxS, hxv⟩ := hsv
    obtain ⟨y, rfl⟩ : x ∈ Set.range (jk q 1) := by rw [hrange1]; exact hxS
    have hyu : y ∈ jk q 1 ⁻¹ᵁ ⟨u, hu⟩ := by rw [htop]; trivial
    have : jk q 1 y ∈ q ⁻¹' {closedPoint A} ∩ (u ∩ v) := ⟨hxS, hyu, hxv⟩
    rw [huv] at this
    exact this
  · have hb0 : (ιk A 1).appTop b = 0 := by
      have hnat := Scheme.ΓSpecIso_naturality
        (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal A ^ 1)))
      have h1 : (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ maximalIdeal A ^ 1))).hom
          ((ιk A 1).appTop b) = Ideal.Quotient.mk (maximalIdeal A ^ 1)
            ((Scheme.ΓSpecIso (CommRingCat.of A)).hom b) := by
        have := congrArg (fun g => (CommRingCat.Hom.hom g) b) hnat
        simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
          CommRingCat.hom_ofHom] at this
        exact this
      have h2 : Ideal.Quotient.mk (maximalIdeal A ^ 1)
          ((Scheme.ΓSpecIso (CommRingCat.of A)).hom b) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, pow_one, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu'
        exact hbu (by simpa using hu'.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)
      rw [h2] at h1
      exact (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ maximalIdeal A ^
        1))).commRingCatIsoToRingEquiv.injective
        (h1.trans (map_zero _).symm)
    have hzero : (jk q 1).appTop (q.appTop b) = 0 := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, pullback.condition,
        Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, hb0, map_zero]
    have hbot : jk q 1 ⁻¹ᵁ ⟨u, hu⟩ = ⊥ := by
      rw [← hb1, hzero, Scheme.basicOpen_zero]
    obtain ⟨x, hxS, hxu⟩ := hsu
    obtain ⟨y, rfl⟩ : x ∈ Set.range (jk q 1) := by rw [hrange1]; exact hxS
    have hyu : y ∈ jk q 1 ⁻¹ᵁ ⟨u, hu⟩ := hxu
    rw [hbot] at hyu
    exact hyu

end Main

end SolZ1

end

end isPreconnected_preimage_closedPoint_of_isProper_of_bijective_appTop
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
end ProofImplementation
section
open AlgebraicCurves
open AlgebraicCurves.Geometry
open AlgebraicCurves.Geometry.Schemes
open AlgebraicCurves.Geometry.Schemes.Proofs
open AlgebraicCurves.Geometry.Schemes.Proofs.isPreconnected_preimage_closedPoint_of_isProper_of_bijective_appTop
universe u

open AlgebraicGeometry in
theorem AlgebraicGeometry.isPreconnected_preimage_closedPoint_of_isProper_of_bijective_appTop
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q]
    (hq : Function.Bijective q.appTop) :
    IsPreconnected (q ⁻¹' {IsLocalRing.closedPoint A}) :=
  SolZ1.main q hq
end

end Src_DotTwoNeronPort277

section Src_DotTwoProperPowerImageFixedDetDraft

open AlgebraicGeometry CategoryTheory
open GoodReductionJacobian NeronModelInfra
open scoped TensorProduct

namespace DotTwoMerel.ProperPowerImageFixedDetDraft
noncomputable section

open NativePowerBaseChangeDraft NativePowerPointFactorDraft

private theorem nat_exp_of_padic_power_sq
    {ℓ : ℕ} [Fact ℓ.Prime] {q d g : ℕ} (hq : 2 ≤ q)
    (h : ((q : ℚ_[ℓ]) ^ d) ^ 2 = (q : ℚ_[ℓ]) ^ (2 * g)) : d = g := by
  rw [← pow_mul] at h
  have hh : q ^ (d * 2) = q ^ (2 * g) := by exact_mod_cast h
  have hh' := Nat.pow_right_injective hq hh
  omega

theorem no_strict_proper_power_image_of_rational_fixed_det
    {k L : Type} [Field k] [Fintype k] [Field L] [Algebra k L] [IsAlgClosure k L]
    (H P : CommGrp (Over (Spec (CommRingCat.of k))))
    [IsProper P.X.hom] [Smooth P.X.hom] [GeometricallyConnected P.X.hom]
    (σ : L →ₐ[k] L) (hσ : ∀ z : L, σ z = z ^ Fintype.card k)
    (p ℓ m : ℕ) [CharP k p] [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    (a : H ⟶ P) (i : P ⟶ H) [IsClosedImmersion i.hom.hom.hom.left]
    (hf : a ≫ i = nativePower H (p ^ m)) {g : ℕ}
    (hdim : topologicalKrullDim P.X.left < (g : WithBot ℕ∞))
    (hdet : finiteFieldCoeffTateDet H σ ℓ ^ 2 = (Fintype.card k : ℚ_[ℓ]) ^ (2 * g)) :
    False := by
  let y := groupIdentityPoint P
  let _ : Nonempty P.X.left := ⟨y⟩
  let _ : ConnectedSpace P.X.left := GeometricallyConnected.connectedSpace_of_subsingleton
    (f := P.X.hom)
  obtain ⟨d, hd⟩ :=
    (relativeGroupLawOfBundledCommGrp P).exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  let _ : SmoothOfRelativeDimension d P.X.hom := hd
  have hPd : topologicalKrullDim P.X.left = (d : WithBot ℕ∞) :=
    le_antisymm (SmoothOfRelativeDimension.topologicalKrullDim_le P.X.hom d)
      (SmoothOfRelativeDimension.le_topologicalKrullDim P.X.hom d)
  have hlt : d < g := by
    rw [hPd] at hdim
    exact_mod_cast hdim
  let _ : Mono i.hom.hom.hom := Over.mono_of_mono_left _
  have hcop : ℓ.Coprime (p ^ m) := by
    simpa only [pow_one] using Nat.coprime_pow_primes 1 m
      (Fact.out : ℓ.Prime) (Fact.out : p.Prime) hpℓ.symm
  have hndvd := (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mp hcop
  have htransfer : finiteFieldCoeffTateDet H σ ℓ = finiteFieldCoeffTateDet P σ ℓ :=
    finiteFieldCoeff_det_eq_of_mul_factor i a ℓ (p ^ m) hndvd
      (finiteFieldTestAdditiveMap_factor_nativePower (L := L) a i (p ^ m) hf) σ
  have hP := finiteFieldNativeTate_det_of_power_allDims P d hPd y σ hσ p ℓ hpℓ
  rw [htransfer, hP] at hdet
  have heq := nat_exp_of_padic_power_sq (ℓ := ℓ) (q := Fintype.card k)
    (by exact Fintype.one_lt_card) hdet
  exact (ne_of_lt hlt) heq

end
end DotTwoMerel.ProperPowerImageFixedDetDraft

end Src_DotTwoProperPowerImageFixedDetDraft

section Src_DotTwoSemiabelianActionProper

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace DotTwoMerel
universe u
noncomputable section

theorem semiabelian_projection_isIso_of_maximal_action
    {K : Type u} [Field K] {G : CommGrp (Over (Spec (CommRingCat.of K)))}
    (E : SemiabelianExtension G)
    {r : ℕ} (e : E.torus ≅ GroupSchemes.splitTorus K r)
    {S D : Type*} [Ring S] [DivisionRing D] [Algebra ℚ D] {g : ℕ}
    (a : S → (G ⟶ G)) (hone : a 1 = 𝟙 G)
    (hmul : ∀ x y, a (x * y) = a y ≫ a x)
    (hadd : ∀ x y, a (x + y) = pointwiseTorusProduct (a x) (a y))
    (ed : D ≃ₐ[ℚ] (ℚ ⊗[ℤ] S)) (hg : 0 < g)
    (hD : Module.finrank ℚ D = 2 * g)
    (hdim : topologicalKrullDim G.X.left ≤ (g : WithBot ℕ∞)) :
    IsIso E.projection.hom.hom.hom.left :=
  semiabelian_projection_isIso_of_split_torus_action_dim E torus_proper_hom_trivial
    e a hone hmul hadd ed hg hD hdim

end
end DotTwoMerel

end Src_DotTwoSemiabelianActionProper

section Src_DotTwoTamePort087

noncomputable section

open Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

universe u v

theorem primitive_irreducible_reduction_natDegree_zero_of_leadingCoeff_nonunit_of_roots_eq
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (B : ValuationSubring L)
    [V.valuation.HasExtension B.valuation]
    (Q : Polynomial V) (hQprim : Q.IsPrimitive)
    (hQirr : Irreducible (Q.map V.subtype))
    [IsSplittingField K L (Q.map V.subtype)]
    (hlead : ¬ IsUnit Q.leadingCoeff)
    (hrootsEq : ∀ {a b : L},
      a ∈ ((Q.map V.subtype).map (algebraMap K L)).roots →
      b ∈ ((Q.map V.subtype).map (algebraMap K L)).roots →
      B.valuation a = B.valuation b) :
    (Q.map (IsLocalRing.residue V)).natDegree = 0 := by
  let p : Polynomial K := Q.map V.subtype
  let F : Polynomial L := p.map (algebraMap K L)
  let roots : Multiset L := F.roots
  have hsplit : F.Splits := by
    change (p.map (algebraMap K L)).Splits
    exact IsSplittingField.splits L p
  have hFnat : F.natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective p
  have hcardpos : 0 < roots.card := by
    rw [← hsplit.natDegree_eq_card_roots, hFnat]
    exact hQirr.natDegree_pos
  obtain ⟨α, hα⟩ := Multiset.card_pos_iff_exists_mem.mp hcardpos
  have hall : ∀ β ∈ roots, B.valuation β = B.valuation α := by
    intro β hβ
    exact hrootsEq hβ hα
  have hconst : IsUnit (Q.coeff 0) := by
    by_contra hconst
    exact
      ((open DiscreteValuationField in
        not_all_roots_same_valuation_of_primitive_irreducible_endpoints_nonunit)
        V B hQprim hQirr hsplit hlead hconst hα) hall
  have hconstBase : V.valuation (Q.coeff 0 : K) = 1 :=
    (V.valuation_eq_one_iff (Q.coeff 0)).mp hconst
  have hconstTarget :
      B.valuation (algebraMap K L (Q.coeff 0 : K)) = 1 :=
    (Valuation.HasExtension.val_map_eq_one_iff
      V.valuation B.valuation (Q.coeff 0 : K)).mpr hconstBase
  have hleadMax : Q.leadingCoeff ∈ IsLocalRing.maximalIdeal V :=
    (IsLocalRing.mem_maximalIdeal Q.leadingCoeff).mpr hlead
  have hleadBase : V.valuation (Q.leadingCoeff : K) < 1 :=
    (V.valuation_lt_one_iff Q.leadingCoeff).mp hleadMax
  have hleadTarget :
      B.valuation (algebraMap K L (Q.leadingCoeff : K)) < 1 :=
    (Valuation.HasExtension.val_map_lt_one_iff
      V.valuation B.valuation (Q.leadingCoeff : K)).mpr hleadBase
  have hinjVK : Function.Injective (algebraMap V K) := by
    intro x y hxy
    exact Subtype.ext hxy
  have halgVK (x : V) : algebraMap V K x = (x : K) := rfl
  have hleadF :
      F.leadingCoeff = algebraMap K L (Q.leadingCoeff : K) := by
    rw [Polynomial.leadingCoeff_map_of_injective (algebraMap K L).injective]
    change algebraMap K L ((Q.map V.subtype).leadingCoeff) = _
    rw [Polynomial.leadingCoeff_map_of_injective V.subtype_injective]
    rfl
  have hcoeffFactor (j : ℕ) :
      algebraMap K L (Q.coeff j : K) =
        algebraMap K L (Q.leadingCoeff : K) *
          ((roots.map (fun x =>
            Polynomial.X - Polynomial.C x)).prod).coeff j := by
    have hcoeffSplit := congrArg (fun q : Polynomial L => q.coeff j)
      hsplit.eq_prod_roots
    simp only [Polynomial.coeff_C_mul] at hcoeffSplit
    rw [hleadF] at hcoeffSplit
    simpa [roots, F, p, Polynomial.coeff_map, halgVK] using hcoeffSplit
  let t : B.ValueGroup := B.valuation α
  have hroots : ∀ β ∈ roots, B.valuation β = t := by
    intro β hβ
    exact hall β hβ
  have hconstFactor :
      B.valuation (algebraMap K L (Q.coeff 0 : K)) =
        B.valuation (algebraMap K L (Q.leadingCoeff : K)) *
          t ^ roots.card := by
    calc
      B.valuation (algebraMap K L (Q.coeff 0 : K)) =
          B.valuation (F.coeff 0) := by
        simp [F, p, Polynomial.coeff_map]
      _ = B.valuation
          (((-1) ^ F.natDegree) * F.leadingCoeff * roots.prod) := by
        rw [hsplit.coeff_zero_eq_leadingCoeff_mul_prod_roots]
      _ = B.valuation (algebraMap K L (Q.leadingCoeff : K)) *
          B.valuation roots.prod := by
        rw [B.valuation.map_mul, B.valuation.map_mul]
        rw [hleadF, B.valuation.map_pow, B.valuation.map_neg,
          B.valuation.map_one, one_pow, one_mul]
      _ = B.valuation (algebraMap K L (Q.leadingCoeff : K)) *
          t ^ roots.card := by
        rw [DiscreteValuationField.valuation_multiset_prod_eq_pow_card_of_eq
          B.valuation t roots hroots]
  have ht : 1 < t := by
    by_contra hnot
    have htle : t ≤ 1 := not_lt.mp hnot
    have hpow : t ^ roots.card ≤ 1 := pow_le_one₀ (bot_le : 0 ≤ t) htle
    have hlt :
        B.valuation (algebraMap K L (Q.leadingCoeff : K)) *
            t ^ roots.card < 1 := by
      exact mul_lt_one_of_lt_of_le hleadTarget hpow
    rw [← hconstFactor, hconstTarget] at hlt
    exact lt_irrefl 1 hlt
  have hleadTargetPos :
      0 < B.valuation (algebraMap K L (Q.leadingCoeff : K)) := by
    apply (Valuation.pos_iff B.valuation).2
    intro hzero
    have hzeroK : (Q.leadingCoeff : K) = 0 := by
      apply (algebraMap K L).injective
      simpa using hzero
    have hzeroV : Q.leadingCoeff = 0 := V.subtype_injective hzeroK
    exact Q.leadingCoeff_ne_zero.mpr hQprim.ne_zero hzeroV
  have hpositiveCoeff (j : ℕ) (hj : 0 < j) :
      V.valuation (Q.coeff j : K) < 1 := by
    have hprod :=
      DiscreteValuationField.valuation_coeff_prod_X_sub_C_lt_coeff_zero_of_one_lt
        B.valuation roots (fun β hβ => by rw [hroots β hβ]; exact ht) j hj
    have htarget :
        B.valuation (algebraMap K L (Q.coeff j : K)) <
          B.valuation (algebraMap K L (Q.coeff 0 : K)) := by
      rw [hcoeffFactor j, hcoeffFactor 0,
        B.valuation.map_mul, B.valuation.map_mul]
      exact mul_lt_mul_of_pos_left hprod hleadTargetPos
    have htargetOne :
        B.valuation (algebraMap K L (Q.coeff j : K)) < 1 := by
      rwa [hconstTarget] at htarget
    exact
      (Valuation.HasExtension.val_map_lt_one_iff
        V.valuation B.valuation (Q.coeff j : K)).mp htargetOne
  apply Polynomial.eq_C_coeff_zero_iff_natDegree_eq_zero.mp
  ext j
  cases j with
  | zero => exact Polynomial.coeff_C_zero.symm
  | succ j =>
      rw [Polynomial.coeff_map]
      simp only [Polynomial.coeff_C, Nat.succ_ne_zero, ite_false]
      exact (IsLocalRing.residue_eq_zero_iff (Q.coeff (j + 1))).2
        ((V.valuation_lt_one_iff (Q.coeff (j + 1))).mpr
          (hpositiveCoeff (j + 1) (Nat.succ_pos j)))

end Valuations
end AlgebraicNumberTheory

end

end Src_DotTwoTamePort087
