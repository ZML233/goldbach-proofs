import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Conjectures.Erdos.MerelMaximalWeil.M006
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M023
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M037
import Conjectures.Erdos.MerelMaximalWeil.M040
import Conjectures.Erdos.MerelMaximalWeil.M041
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M055
import Conjectures.Erdos.MerelMaximalWeil.M056
import Conjectures.Erdos.MerelMaximalWeil.M064
import Conjectures.Erdos.MerelMaximalWeil.M083
import Conjectures.Erdos.MerelMaximalWeil.M087
import Conjectures.Erdos.MerelMaximalWeil.M092
import Conjectures.Erdos.MerelMaximalWeil.M093

section Src_DotTwoCharZeroClosureTorsionRankDraft

open CategoryTheory AlgebraicGeometry GoodReductionJacobian NeronModelInfra
namespace DotTwoMerel.CharZeroRank
noncomputable section
universe u

def nativeAlgPoints_addEquiv_of_algEquiv
    {K A B : Type u} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of K)}
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (e : A ≃ₐ[K] B) :
    L.AlgPoints hc A ≃+ L.AlgPoints hc B := by
  let p := RelativeGroupLaw.AlgPoints.map (L := L) (hc := hc) e.toAlgHom
  let q := RelativeGroupLaw.AlgPoints.map (L := L) (hc := hc) e.symm.toAlgHom
  have hp : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K A :=
    AlgHom.ext fun x => e.symm_apply_apply x
  have hq : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id K B :=
    AlgHom.ext fun x => e.apply_symm_apply x
  have hl : q.comp p = AddMonoidHom.id (L.AlgPoints hc A) := by
    calc
      _ = RelativeGroupLaw.AlgPoints.map (L := L) (hc := hc) (e.symm.toAlgHom.comp e.toAlgHom) :=
        (RelativeGroupLaw.AlgPoints.map_comp (L := L) (hc := hc) e.toAlgHom e.symm.toAlgHom).symm
      _ = RelativeGroupLaw.AlgPoints.map (L := L) (hc := hc) (AlgHom.id K A) :=
        congrArg (fun a : A →ₐ[K] A => RelativeGroupLaw.AlgPoints.map (L := L) (hc := hc) a) hp
      _ = _ := RelativeGroupLaw.AlgPoints.map_id (L := L) (hc := hc) (T := A)
  have hr : p.comp q = AddMonoidHom.id (L.AlgPoints hc B) := by
    calc
      _ = RelativeGroupLaw.AlgPoints.map (L := L) (hc := hc) (e.toAlgHom.comp e.symm.toAlgHom) :=
        (RelativeGroupLaw.AlgPoints.map_comp (L := L) (hc := hc) e.symm.toAlgHom e.toAlgHom).symm
      _ = RelativeGroupLaw.AlgPoints.map (L := L) (hc := hc) (AlgHom.id K B) :=
        congrArg (fun a : B →ₐ[K] B => RelativeGroupLaw.AlgPoints.map (L := L) (hc := hc) a) hq
      _ = _ := RelativeGroupLaw.AlgPoints.map_id (L := L) (hc := hc) (T := B)
  refine { toFun := p, invFun := q, left_inv := ?_, right_inv := ?_, map_add' := p.map_add }
  · intro x
    exact DFunLike.congr_fun hl x
  · intro x
    exact DFunLike.congr_fun hr x

theorem natCard_torsionBy_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (n : ℕ) :
    Nat.card (Submodule.torsionBy ℤ A (n : ℤ)) =
      Nat.card (Submodule.torsionBy ℤ B (n : ℤ)) := by
  apply Nat.card_congr (e.toEquiv.subtypeEquiv ?_)
  intro x
  change x ∈ Submodule.torsionBy ℤ A (n : ℤ) ↔ e x ∈ Submodule.torsionBy ℤ B (n : ℤ)
  simp only [Submodule.mem_torsionBy_iff]
  constructor
  · intro hx
    rw [← map_zsmul, hx, map_zero]
  · intro hx
    apply e.injective
    simpa only [map_zsmul, map_zero] using hx

theorem charZero_natCard_native_torsion_of_isAlgClosure
    {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {X : Scheme} {f : X ⟶ Spec (.of K)} [IsProper f] [Smooth f] [GeometricallyConnected f]
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    {g : ℕ} (hdim : topologicalKrullDim X = g) (n : ℕ) (hn : IsUnit (n : K)) :
    Nat.card (Submodule.torsionBy ℤ (L.AlgPoints hc Ω) (n : ℤ)) = n ^ (2*g) := by
  let e := nativeAlgPoints_addEquiv_of_algEquiv L hc (IsAlgClosure.equiv K Ω (AlgebraicClosure K))
  exact (natCard_torsionBy_congr e n).trans (charZero_natCard_native_torsion L hc hdim n hn)
end
end DotTwoMerel.CharZeroRank

end Src_DotTwoCharZeroClosureTorsionRankDraft

section Src_DotTwoExactFieldReceiver

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open NeronModelInfra GoodReductionJacobian

namespace DotTwoMerel
universe u

theorem model_receiver_of_good_model_on_field_points_exact_residue
    {R Q F K k : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field Q] [Field F] [Field K] [Field k] [Algebra R K] [IsFractionRing R K]
    (X : Over (Spec (CommRingCat.of Q)))
    (J : ∀ T : Over (Spec (CommRingCat.of Q)), AddCommGroup (T ⟶ X))
    (hn : ∀ (T U : Over (Spec (CommRingCat.of Q))) (a : T ⟶ U) (x y : U ⟶ X),
      a ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (a ≫ x) (a ≫ y))
    {Y : Scheme.{u}} {f : Y ⟶ Spec (CommRingCat.of R)}
    [Smooth f] [IsProper f] [GeometricallyConnected f] [Smooth X.hom]
    (G : RelativeGroupLaw R f) (hc : G.IsCommutative)
    (c : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of Q))
    (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of Q))
    (a : F →+* K) (ha : Spec.map (CommRingCat.ofHom a) ≫ c = b)
    (I : let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
      Over.mk (pullback.snd X.hom b) ≅ Over.mk (pullback.snd f j))
    (hI : let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
      let Gq := overRelativeGroupLaw X J hn
      let hq : Gq.IsCommutative := overRelativeGroupLaw_comm X J hn
      let _ := overFibreAddCommGroup Gq hq b (Over.mk (𝟙 _))
      let _ := overFibreAddCommGroup G hc j (Over.mk (𝟙 _))
      ∀ x y : FibreTerminalPoint b X.hom,
        (x + y) ≫ I.hom = (x ≫ I.hom) + (y ≫ I.hom))
    (ek : IsLocalRing.ResidueField R ≃+* k)
    (g : ℕ) (hg : topologicalKrullDim X.left = g)
    (p : ℕ) (hp : p.Prime) [CharP (IsLocalRing.ResidueField R) p] :
    let B := Spec (CommRingCat.of k)
    let _ := J (Over.mk c)
    ∃ (Z : Over B) (Jz : ∀ T : Over B, AddCommGroup (T ⟶ Z)),
      IsProper Z.hom ∧ Smooth Z.hom ∧ GeometricallyConnected Z.hom ∧
      PointAdditionNatural Z Jz ∧ topologicalKrullDim Z.left = g ∧
      let _ := Jz (Over.mk (𝟙 B))
      ∃ ρ : (Over.mk c ⟶ X) →+ (Over.mk (𝟙 B) ⟶ Z),
        ∀ x : Over.mk c ⟶ X,
          IsOfFinAddOrder x → Nat.Coprime (addOrderOf x) p → ρ x = 0 → x = 0 := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let Gq := overRelativeGroupLaw X J hn
  let _ := J (Over.mk c)
  let e : pullback f j ≅ pullback X.hom b := ((Over.forget _).mapIso I).symm
  exact model_receiver_of_good_model_exact_residue (K := K) G hc Gq b e ek g hg p hp
    (original_modelFibrePointExtension X J hn G hc c b j a ha I hI)
    (original_modelFibrePointExtension_injective X J hn G hc c b j a ha I hI)

end DotTwoMerel

end Src_DotTwoExactFieldReceiver

section Src_DotTwoGeometricTateCoeffEquivDraft

open AlgebraicGeometry CategoryTheory GoodReductionJacobian

namespace DotTwoMerel
noncomputable section

theorem tateMap_bijective_of_powTors
    {ℓ : ℕ} [Fact ℓ.Prime] {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N)
    (hi : ∀ n x y, ((ℓ ^ n : ℕ) : ℤ) • x = 0 → ((ℓ ^ n : ℕ) : ℤ) • y = 0 → f x = f y → x = y)
    (hs : ∀ n y, ((ℓ ^ n : ℕ) : ℤ) • y = 0 →
      ∃ x, ((ℓ ^ n : ℕ) : ℤ) • x = 0 ∧ f x = y) :
    Function.Bijective (TateModule.map ℓ f) := by
  constructor
  · intro x y h
    apply Subtype.ext
    funext n
    exact hi n _ _ (TateModule.torsion x n) (TateModule.torsion y n)
      (congrArg (fun z : TateModule ℓ N => (z : ℕ → N) n) h)
  · intro y
    choose x hx hfx using fun n => hs n ((y : ℕ → N) n) (TateModule.torsion y n)
    have hc (n : ℕ) : (ℓ : ℤ) • x (n + 1) = x n := by
      apply hi n _ _ _ (hx n)
      · change f ((ℓ : ℤ) • x (n + 1)) = f (x n)
        rw [map_zsmul, hfx, hfx]
        exact TateModule.compat y n
      · change ((ℓ ^ n : ℕ) : ℤ) • ((ℓ : ℤ) • x (n + 1)) = 0
        rw [← mul_smul, ← Nat.cast_mul, ← pow_succ]
        exact hx (n + 1)
    refine ⟨⟨x, fun n => ⟨hx n, hc n⟩⟩, Subtype.ext (funext hfx)⟩

def geomTateCoeffEquiv
    {K C Ω : Type} [Field K] [CharZero K] [Field C] [IsAlgClosed C] [Field Ω]
    [Algebra K C] [Algebra K Ω] {A : Scheme} {f : A ⟶ Spec (.of K)} [IsProper f] [Smooth f]
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (ℓ : ℕ) [Fact ℓ.Prime]
    (ι : C →ₐ[K] Ω) : TateModule ℓ (L.AlgPoints hc C) ≃ₗ[ℤ_[ℓ]] TateModule ℓ (L.AlgPoints hc Ω) := by
  let m (n : ℕ) : ℕ+ := ⟨ℓ ^ n, pow_pos (Fact.out : ℓ.Prime).pos _⟩
  have hm (n : ℕ) : IsUnit ((m n : ℕ) : K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (m n).pos.ne')
  let E (n : ℕ) := geomTorsionCoeffEquiv L hc (m n) (hm n) ι
  refine LinearEquiv.ofBijective (TateModule.map ℓ (RelativeGroupLaw.AlgPoints.map ι))
    (tateMap_bijective_of_powTors _ ?_ ?_)
  · intro n x y hx hy h
    let x' : ProCGroups.torsionLevel (L.AlgPoints hc C) (m n) :=
      ⟨x, by change (ℓ ^ n : ℕ) • x = 0; simpa only [natCast_zsmul] using hx⟩
    let y' : ProCGroups.torsionLevel (L.AlgPoints hc C) (m n) :=
      ⟨y, by change (ℓ ^ n : ℕ) • y = 0; simpa only [natCast_zsmul] using hy⟩
    exact congrArg Subtype.val ((E n).injective (Subtype.ext h : E n x' = E n y'))
  · intro n y hy
    let y' : ProCGroups.torsionLevel (L.AlgPoints hc Ω) (m n) :=
      ⟨y, by change (ℓ ^ n : ℕ) • y = 0; simpa only [natCast_zsmul] using hy⟩
    obtain ⟨x, hx⟩ := (E n).surjective y'
    exact ⟨x.1, by have h := x.2; change (ℓ ^ n : ℕ) • x.1 = 0 at h; simpa only [natCast_zsmul] using h, congrArg Subtype.val hx⟩

theorem det_of_tate_intertwiner
    {ℓ : ℕ} [Fact ℓ.Prime] {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (e : TateModule ℓ M ≃ₗ[ℤ_[ℓ]] TateModule ℓ N)
    (a : Module.End ℤ_[ℓ] (TateModule ℓ M)) (b : Module.End ℤ_[ℓ] (TateModule ℓ N))
    (h : ∀ x, e (a x) = b (e x)) : LinearMap.det a = LinearMap.det b := by
  have hb : ((e.toLinearMap.comp a).comp e.symm.toLinearMap) = b := by
    apply LinearMap.ext
    intro y
    change e (a (e.symm y)) = b y
    rw [h, e.apply_symm_apply]
  rw [← hb]
  exact (LinearMap.det_conj a e).symm

end
end DotTwoMerel

end Src_DotTwoGeometricTateCoeffEquivDraft

section Src_DotTwoNativeFiniteFieldFrobeniusAllDimsDraft

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct CategoryTheory.MonObj

namespace DotTwoMerel

noncomputable section

def finiteFieldCoeffTateDet
    {k L : Type} [Field k] [CommRing L] [Algebra k L]
    (B : CommGrp (Over (Spec (CommRingCat.of k)))) (σ : L →ₐ[k] L)
    (ℓ : ℕ) [Fact ℓ.Prime] : ℚ_[ℓ] :=
  LinearMap.det ((TateModule.map ℓ (finiteFieldCoeffPointAction B σ)).baseChange ℚ_[ℓ])

theorem finiteFieldNativeTate_det_of_power_allDims
    {k L : Type} [Field k] [Fintype k] [Field L] [Algebra k L] [IsAlgClosure k L]
    (B : CommGrp (Over (Spec (CommRingCat.of k))))
    [IsProper B.X.hom] [Smooth B.X.hom] [GeometricallyConnected B.X.hom]
    (g : ℕ) (hdim : topologicalKrullDim B.X.left = g) (y : B.X.left)
    (σ : L →ₐ[k] L) (hσ : ∀ a : L, σ a = a ^ Fintype.card k)
    (p ℓ : ℕ) [CharP k p] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ) :
    finiteFieldCoeffTateDet B σ ℓ = (Fintype.card k : ℚ_[ℓ]) ^ g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · classical
    obtain ⟨b⟩ := FiniteNativeTateRankDraft.finiteNativeTate_nonempty_basis (L := L) B 0 hdim y p ℓ hpℓ
    let b' := b.baseChange ℚ_[ℓ]
    have hzero : Module.finrank ℚ_[ℓ]
        (ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ (Additive (finiteFieldTestObj k L ⟶ B.X))) = 0 :=
      (Module.finrank_eq_card_basis b').trans (by simp)
    rw [finiteFieldCoeffTateDet, pow_zero]
    exact LinearMap.det_eq_one_of_finrank_eq_zero hzero _
  · exact finiteFieldNativeTate_det_of_power B g hg hdim y σ hσ p ℓ hpℓ

end

end DotTwoMerel

end Src_DotTwoNativeFiniteFieldFrobeniusAllDimsDraft

section Src_DotTwoNativeIdentityTateDraft

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace DotTwoMerel
universe u v

theorem tateMap_bijective_of_finite_range_quotient
    {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Injective f) [Finite (B ⧸ f.range)]
    (ℓ : ℕ) [Fact ℓ.Prime] : Function.Bijective (TateModule.map ℓ f) := by
  classical
  constructor
  · intro x z hxz
    apply Subtype.ext
    funext n
    exact hf (congrArg (fun w : TateModule ℓ B => (w : ℕ → B) n) hxz)
  · intro y
    have hy (n : ℕ) : ∃ a : A, f a = (y : ℕ → B) n :=
      AddMonoidHom.mem_range.mp
        (compatiblePrimePow_mem_of_finite_quotient f.range (Fact.out : ℓ.Prime)
          (y : ℕ → B)
          (fun i => by simpa only [natCast_zsmul] using TateModule.torsion y i)
          (fun i => by simpa only [natCast_zsmul] using TateModule.compat y i) n)
    choose x hx using hy
    let z : TateModule ℓ A := ⟨x, fun n => ⟨by
      apply hf
      simpa only [map_zsmul, hx, map_zero] using TateModule.torsion y n, by
      apply hf
      simpa only [map_zsmul, hx] using TateModule.compat y n⟩⟩
    exact ⟨z, Subtype.ext (funext hx)⟩

theorem nativeAdditiveFieldPointMap_injective {K : Type u} [Field K]
    {H G : CommGrp (Over (Spec (CommRingCat.of K)))} (i : H ⟶ G)
    [IsOpenImmersion i.hom.hom.hom.left] :
    Function.Injective (nativeAdditiveFieldPointMap i) := by
  letI : Mono i.hom.hom.hom := Over.mono_of_mono_left _
  intro x y hxy
  apply Additive.ext
  apply (cancel_mono i.hom.hom.hom).mp
  exact congrArg (fun a : nativeAdditiveFieldPoints G => a.toMul) hxy

noncomputable def nativeIdentityTateEquiv {K : Type u} [Field K]
    {H G : CommGrp (Over (Spec (CommRingCat.of K)))} (i : H ⟶ G)
    [IsOpenImmersion i.hom.hom.hom.left] [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
    (hrange : Set.range i.hom.hom.hom.left = connectedComponent (groupIdentityPoint G))
    (ℓ : ℕ) [Fact ℓ.Prime] :
    TateModule ℓ (nativeAdditiveFieldPoints H) ≃ₗ[ℤ_[ℓ]]
      TateModule ℓ (nativeAdditiveFieldPoints G) := by
  letI : Finite (nativeAdditiveFieldPoints G ⧸ (nativeAdditiveFieldPointMap i).range) :=
    finite_nativeFieldPointQuotient i hrange
  exact LinearEquiv.ofBijective (TateModule.map ℓ (nativeAdditiveFieldPointMap i))
    (tateMap_bijective_of_finite_range_quotient _ (nativeAdditiveFieldPointMap_injective i) ℓ)

theorem exists_nativeIdentityTateEquiv {K : Type u} [Field K]
    (G : CommGrp (Over (Spec (CommRingCat.of K))))
    [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom] (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (H : CommGrp (Over (Spec (CommRingCat.of K)))) (i : H ⟶ G),
      IsOpenImmersion i.hom.hom.hom.left ∧ IsClosedImmersion i.hom.hom.hom.left ∧
      GeometricallyConnected H.X.hom ∧
      Set.range i.hom.hom.hom.left = connectedComponent (groupIdentityPoint G) ∧
      ∃ e : TateModule ℓ (nativeAdditiveFieldPoints H) ≃ₗ[ℤ_[ℓ]]
          TateModule ℓ (nativeAdditiveFieldPoints G),
        e.toLinearMap = TateModule.map ℓ (nativeAdditiveFieldPointMap i) := by
  obtain ⟨H, i, hi, hc, hgc, hr⟩ := exists_native_identity_component G
  letI : IsOpenImmersion i.hom.hom.hom.left := hi
  exact ⟨H, i, hi, hc, hgc, hr, nativeIdentityTateEquiv i hr ℓ, rfl⟩

end DotTwoMerel

end Src_DotTwoNativeIdentityTateDraft

section Src_DotTwoNativePowerImageGeometricRetagDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace DotTwoMerel.NativePowerImageGeometricRetagDraft
noncomputable section
universe u

open NativePowerBaseChangeDraft FlatImagePropertiesDraft


theorem fibreMap_eq_geometric_native_power_factor
    {k : Type u} [Field k] {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (H : (CommGrp (Over (Spec (CommRingCat.of (k)))))) (f : H ⟶ H) (n : ℕ) (hf : f = nativePower H n)
    {B : Scheme.{u}} (b : pullback H.X.hom t ⟶ B) (z : B ⟶ pullback H.X.hom t)
    (he : b ≫ z = (nativePower ((Over.pullback t).mapCommGrp.obj H) n).hom.hom.hom.left) :
    fibreMap H.X.hom H.X.hom t f.hom.hom.hom.left (Over.w f.hom.hom.hom) = b ≫ z := by
  subst f
  exact (nativePower_fibreMap t H n).symm.trans he.symm

theorem exists_proper_image_of_native_geometric_power_factor
    {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    (H : (CommGrp (Over (Spec (CommRingCat.of (k)))))) [Smooth H.X.hom] [IsSeparated H.X.hom] [QuasiCompact H.X.hom]
    [GeometricallyConnected H.X.hom] (f : H ⟶ H) (n : ℕ) (hf : f = nativePower H n)
    {B : Scheme.{u}}
    (b : pullback H.X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ B)
    (z : B ⟶ pullback H.X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    [hb : IsSchemeTheoreticallyDominant b]
    [hz : IsProper (z ≫ pullback.snd H.X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))] :
    let t := Spec.map (CommRingCat.ofHom (algebraMap k K))
    (b ≫ z = (nativePower ((Over.pullback t).mapCommGrp.obj H) n).hom.hom.hom.left) →
    ∃ (P : (CommGrp (Over (Spec (CommRingCat.of (k)))))) (a : H ⟶ P) (i : P ⟶ H),
      a ≫ i = f ∧ IsClosedImmersion i.hom.hom.hom.left ∧
        IsProper P.X.hom ∧ Smooth P.X.hom ∧ GeometricallyConnected P.X.hom ∧
        topologicalKrullDim P.X.left ≤ topologicalKrullDim B := by
  intro t he
  have h : fibreMap H.X.hom H.X.hom t f.hom.hom.hom.left (Over.w f.hom.hom.hom) = b ≫ z :=
    fibreMap_eq_geometric_native_power_factor t H f n hf b z he
  exact ProperNativeImageDraft.exists_native_proper_image (K := K) H f (B := B) b z h

end
end DotTwoMerel.NativePowerImageGeometricRetagDraft

end Src_DotTwoNativePowerImageGeometricRetagDraft

section Src_DotTwoNativePowerPointFactorDraft

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace DotTwoMerel.NativePowerPointFactorDraft
noncomputable section

open NativePowerBaseChangeDraft

theorem finiteFieldTestAdditiveMap_factor_nativePower
    {k L : Type} [Field k] [CommRing L] [Algebra k L]
    {H P : CommGrp (Over (Spec (CommRingCat.of k)))}
    (a : H ⟶ P) (i : P ⟶ H) (n : ℕ) (hf : a ≫ i = nativePower H n)
    (x : Additive (finiteFieldTestObj k L ⟶ H.X)) :
    finiteFieldTestAdditiveMap i (finiteFieldTestAdditiveMap a x) = n • x := by
  apply Additive.ext
  change ((x.toMul ≫ a.hom.hom.hom) ≫ i.hom.hom.hom) = x.toMul ^ n
  have he := congrArg (fun g : H ⟶ H => g.hom.hom.hom) hf
  change a.hom.hom.hom ≫ i.hom.hom.hom = (nativePower H n).hom.hom.hom at he
  rw [Category.assoc, he, nativePower_point]

theorem finiteFieldTestAdditiveMap_injective_of_closed
    {k L : Type} [Field k] [CommRing L] [Algebra k L]
    {H P : CommGrp (Over (Spec (CommRingCat.of k)))} (i : P ⟶ H)
    [IsClosedImmersion i.hom.hom.hom.left] :
    Function.Injective (finiteFieldTestAdditiveMap i (L := L)) := by
  let _ : Mono i.hom.hom.hom := Over.mono_of_mono_left _
  intro x y e
  apply Additive.ext
  exact (cancel_mono i.hom.hom.hom).mp e

end
end DotTwoMerel.NativePowerPointFactorDraft

end Src_DotTwoNativePowerPointFactorDraft

section Src_DotTwoNeronPort180

private noncomputable local instance s5KaehlerPresheafModule {A : Type*} [CommRing A]
    {X : AlgebraicGeometry.Scheme} (f : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of A))
    (U : X.Opens) :
    Module (X.presheaf.obj (Opposite.op U)) (f.kaehlerPresheaf.obj (Opposite.op U)) :=
  AlgebraicGeometry.Scheme.Hom.kaehlerPresheafModule f U

section

namespace SchemeTheory.TopFormMaps

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

universe u

open AbelianVarieties.NOSProofs.AffineExteriorSections

end TopFormMaps
end SchemeTheory
end
section
open SchemeTheory
open SchemeTheory.TopFormMaps
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

universe u

open AbelianVarieties.NOSProofs.AffineExteriorSections

theorem AlgebraicGeometry.Scheme.Hom.map_topToSections_eq_topToSections_topFormMap
    {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A)) (d : ℕ)
    {U W : X.Opens} (hWU : W ≤ U) :
    let _ : Algebra A Γ(X, U) := f.sectionsAlgebra U
    let _ : Algebra A Γ(X, W) := f.sectionsAlgebra W
    let : Algebra Γ(X, U) Γ(X, W) := (X.presheaf.map (homOfLE hWU).op).hom.toAlgebra
    ∀ [IsScalarTower A Γ(X, U) Γ(X, W)] (η : ⋀[Γ(X, U)]^d (f.kaehlerPresheaf.obj (op U))),
      (f.topDifferentials d).presheaf.map (homOfLE hWU).op (f.topToSections d U η) =
        f.topToSections d W (NeronModelInfra.TopFormOrder.topFormMap A A Γ(X, U) Γ(X, W) d η) := by
  intro algU algW algUW tower η
  exact (ExteriorSections.resD_top f d hWU η).trans
    (congrArg (f.topToSections d W)
      (SchemeTheory.DifferentialPullback.Construction.emap_eq_topFormMap f d hWU η))
end

section

namespace SchemeTheory.TopFormMaps

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

universe u

namespace AffineCharts

theorem exists_ringHom_of_mem {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {F : Type u} [Field F] (φ : Spec (CommRingCat.of F) ⟶ X) (hφ : φ.base (IsLocalRing.closedPoint
      F) ∈ U) :
    ∃ ψ : Γ(X, U) →+* F, Spec.map (CommRingCat.ofHom ψ) ≫ hU.fromSpec = φ := by
  have hr : Set.range φ.base ⊆ Set.range hU.fromSpec.base := by
    rw [IsAffineOpen.range_fromSpec]
    rintro _ ⟨p, rfl⟩
    rw [Subsingleton.elim p (IsLocalRing.closedPoint F)]
    exact hφ
  let θ := IsOpenImmersion.lift hU.fromSpec φ hr
  refine ⟨(Spec.preimage θ).hom, ?_⟩
  rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

theorem ringHom_eq_of_specMap_comp_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {F : Type u} [CommRing F] (ψ₁ ψ₂ : Γ(X, U) →+* F)
    (h : Spec.map (CommRingCat.ofHom ψ₁) ≫ hU.fromSpec = Spec.map (CommRingCat.ofHom ψ₂) ≫
      hU.fromSpec) :
    ψ₁ = ψ₂ := by
  have h1 : Spec.map (CommRingCat.ofHom ψ₁) = Spec.map (CommRingCat.ofHom ψ₂) := (cancel_mono
    _).mp h
  exact congrArg (fun f => f.hom) (Spec.map_injective h1)

end AffineCharts

end TopFormMaps
end SchemeTheory
end
section
open SchemeTheory
open SchemeTheory.TopFormMaps
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

universe u

theorem AlgebraicGeometry.Scheme.Hom.topFormMap_eq_topFormMap_of_specMap_comp_fromSpec_eq
    {K : Type u} [CommRing K] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of K)) (d : ℕ)
    (ω : Γ(g.topDifferentials d, ⊤))
    (F : Type u) [Field F] [Algebra K F]
    (U₁ : X.Opens) (hU₁ : IsAffineOpen U₁) [Algebra Γ(X, U₁) F]
    (hKU₁ : let _ : Algebra K Γ(X, U₁) := g.sectionsAlgebra U₁; IsScalarTower K Γ(X, U₁) F)
    (U₂ : X.Opens) (hU₂ : IsAffineOpen U₂) [Algebra Γ(X, U₂) F]
    (hKU₂ : let _ : Algebra K Γ(X, U₂) := g.sectionsAlgebra U₂; IsScalarTower K Γ(X, U₂) F)
    (hx : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U₁) F)) ≫ hU₁.fromSpec =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U₂) F)) ≫ hU₂.fromSpec)
    (ω₁ : ⋀[Γ(X, U₁)]^d (g.kaehlerPresheaf.obj (op U₁)))
    (hω₁ : g.topToSections d U₁ ω₁ = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω)
    (ω₂ : ⋀[Γ(X, U₂)]^d (g.kaehlerPresheaf.obj (op U₂)))
    (hω₂ : g.topToSections d U₂ ω₂ = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω) :
    let _ : Algebra K Γ(X, U₁) := g.sectionsAlgebra U₁
    let _ : Algebra K Γ(X, U₂) := g.sectionsAlgebra U₂
    NeronModelInfra.TopFormOrder.topFormMap K K Γ(X, U₁) F d ω₁ =
      NeronModelInfra.TopFormOrder.topFormMap K K Γ(X, U₂) F d ω₂ := by
  intro i₁ i₂
  have : IsScalarTower K Γ(X, U₁) F := hKU₁
  have : IsScalarTower K Γ(X, U₂) F := hKU₂
  set x : Spec (CommRingCat.of F) ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U₁) F)) ≫
    hU₁.fromSpec
    with hxdef
  have hp₁ : x.base (IsLocalRing.closedPoint F) ∈ U₁ := by
    have : x.base (IsLocalRing.closedPoint F) ∈ Set.range hU₁.fromSpec.base :=
      ⟨(Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U₁) F))).base (IsLocalRing.closedPoint F), by
        rw [hxdef]; rfl⟩
    rwa [IsAffineOpen.range_fromSpec] at this
  have hp₂ : x.base (IsLocalRing.closedPoint F) ∈ U₂ := by
    have : x.base (IsLocalRing.closedPoint F) ∈ Set.range hU₂.fromSpec.base :=
      ⟨(Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U₂) F))).base (IsLocalRing.closedPoint F), by
        rw [hx]; rfl⟩
    rwa [IsAffineOpen.range_fromSpec] at this
  obtain ⟨_, ⟨W, hW, rfl⟩, hpW, hWle⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x.base (IsLocalRing.closedPoint F) ∈ (U₁
      ⊓ U₂ : X.Opens)
      from ⟨hp₁, hp₂⟩) (U₁ ⊓ U₂).2
  have hW₁ : W ≤ U₁ := fun y hy => (hWle hy).1
  have hW₂ : W ≤ U₂ := fun y hy => (hWle hy).2
  obtain ⟨ψ, hψ⟩ := AffineCharts.exists_ringHom_of_mem hW x hpW
  have hfac₁ : algebraMap Γ(X, U₁) F = ψ.comp (X.presheaf.map (homOfLE hW₁).op).hom := by
    apply AffineCharts.ringHom_eq_of_specMap_comp_fromSpec hU₁
    rw [← hxdef, ← hψ, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, CommRingCat.ofHom_hom,
      hU₁.map_fromSpec hW]
  have hfac₂ : algebraMap Γ(X, U₂) F = ψ.comp (X.presheaf.map (homOfLE hW₂).op).hom := by
    apply AffineCharts.ringHom_eq_of_specMap_comp_fromSpec hU₂
    rw [← hx, ← hψ, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, CommRingCat.ofHom_hom,
      hU₂.map_fromSpec hW]
  let iW : Algebra K Γ(X, W) := g.sectionsAlgebra W
  let a₁ : Algebra Γ(X, U₁) Γ(X, W) := (X.presheaf.map (homOfLE hW₁).op).hom.toAlgebra
  let a₂ : Algebra Γ(X, U₂) Γ(X, W) := (X.presheaf.map (homOfLE hW₂).op).hom.toAlgebra
  let aF : Algebra Γ(X, W) F := ψ.toAlgebra
  have t₁ : IsScalarTower K Γ(X, U₁) Γ(X, W) :=
    SchemeTheory.DifferentialPullback.Construction.tower_sections g hW₁
  have t₂ : IsScalarTower K Γ(X, U₂) Γ(X, W) :=
    SchemeTheory.DifferentialPullback.Construction.tower_sections g hW₂
  have s₁ : IsScalarTower Γ(X, U₁) Γ(X, W) F := IsScalarTower.of_algebraMap_eq' hfac₁
  have s₂ : IsScalarTower Γ(X, U₂) Γ(X, W) F := IsScalarTower.of_algebraMap_eq' hfac₂
  have sK : IsScalarTower K Γ(X, W) F := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq K Γ(X, U₁) F, IsScalarTower.algebraMap_eq Γ(X, U₁) Γ(X, W) F,
      IsScalarTower.algebraMap_eq K Γ(X, U₁) Γ(X, W), RingHom.comp_assoc])
  have hT := Scheme.Hom.topToSections_bijective_of_isAffineOpen g d hW
  have key : NeronModelInfra.TopFormOrder.topFormMap K K Γ(X, U₁) Γ(X, W) d ω₁ =
      NeronModelInfra.TopFormOrder.topFormMap K K Γ(X, U₂) Γ(X, W) d ω₂ := by
    apply hT.1
    rw [← Scheme.Hom.map_topToSections_eq_topToSections_topFormMap g d hW₁ ω₁,
      ← Scheme.Hom.map_topToSections_eq_topToSections_topFormMap g d hW₂ ω₂, hω₁, hω₂,
      ← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← Functor.map_comp, ←
        Functor.map_comp]
    rfl
  have e := congrArg (fun s => NeronModelInfra.TopFormOrder.topFormMap K K Γ(X, W) F d s) key
  have h₁ := @NeronModelInfra.TopFormOrder.topFormMap_topFormMap
    K K K Γ(X, U₁) Γ(X, W) F _ _ _ _ _ _ _ _ _ _
    i₁ iW _ a₁ aF _ s₁ iW t₁ _ _ sK _ _ hKU₁ _ d ω₁
  have h₂ := @NeronModelInfra.TopFormOrder.topFormMap_topFormMap
    K K K Γ(X, U₂) Γ(X, W) F _ _ _ _ _ _ _ _ _ _
    i₂ iW _ a₂ aF _ s₂ iW t₂ _ _ sK _ _ hKU₂ _ d ω₂
  exact h₁.symm.trans (e.trans h₂)
end

section

namespace SchemeTheory.TopFormMaps

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Hom
open AbelianVarieties.NOSProofs.AffineExteriorSections

universe u

end TopFormMaps
end SchemeTheory
end
section
open SchemeTheory
open SchemeTheory.TopFormMaps
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Hom
open AbelianVarieties.NOSProofs.AffineExteriorSections

universe u

theorem AlgebraicGeometry.Scheme.Hom.bijective_smul_topFormMap_of_isFrameOn_of_isPullback
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A)) (gX : X ⟶ Spec (CommRingCat.of B))
    (φ : X ⟶ Y) (hφ : IsPullback φ gX gY (Spec.map (CommRingCat.ofHom (algebraMap A B)))) (d : ℕ)
    [SmoothOfRelativeDimension d gY]
    (U : Y.Opens) (hU : IsAffineOpen U) (s : Γ(gY.topDifferentials d, U)) (hs :
      Scheme.Modules.IsFrameOn s U)
    (η : ⋀[Γ(Y, U)]^d (gY.kaehlerPresheaf.obj (op U)))
    (hη : gY.topToSections d U η = s)
    (W : X.Opens) (hW : IsAffineOpen W) (hWU : W ≤ φ ⁻¹ᵁ U) :
    let _ : Algebra A Γ(Y, U) := gY.sectionsAlgebra U
    let _ : Algebra B Γ(X, W) := gX.sectionsAlgebra W
    let : Algebra Γ(Y, U) Γ(X, W) := (φ.appLE U W hWU).hom.toAlgebra
    ∀ [Algebra A Γ(X, W)] [IsScalarTower A B Γ(X, W)] [IsScalarTower A Γ(Y, U) Γ(X, W)],
      Function.Bijective fun c : Γ(X, W) =>
        c • NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, W) d η := by
  intro algU algW algUW iA iT₁ iT₂
  subst hη
  obtain ⟨θ, hθ⟩ :=
    Scheme.Hom.exists_hom_pullback_topDifferentials_map_pullbackLocalSection_topToSections_eq gY
      gX φ hφ.w d
  have : IsIso θ :=
    isIso_of_map_pullbackLocalSection_topToSections_eq_of_isPullback_of_smoothOfRelativeDimension
      gY gX φ hφ d θ hθ
  have hfr : Scheme.Modules.IsFrameOn
      ((asIso θ).hom.app (φ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection φ (gY.topToSections d U
        η))) (φ ⁻¹ᵁ U) :=
    (Scheme.Modules.IsFrameOn.pullbackLocalSection φ hs).map_iso (asIso θ)
  have hb := hfr.bijective hWU hWU
  have hchart := hθ U hU W hW hWU η
  rw [asIso_hom, hchart] at hb
  have hT := Scheme.Hom.topToSections_bijective_of_isAffineOpen gX d hW
  have hlin (c : Γ(X, W)) (x : ⋀[Γ(X, W)]^d (Ω[Γ(X, W)⁄B])) :
      gX.topToSections d W (c • x) = c • gX.topToSections d W x := by
    refine (ExteriorSections.topToSections_eq gX d W (c • x)).trans ?_
    refine (congrArg (ExteriorSections.unitD gX d W)
      ((exteriorPower.map d (gX.kaehlerToSectionsₗ W)).map_smul c x)).trans ?_
    exact (ExteriorSections.unitD_smul gX d W c _).trans
      (congrArg (c • ·) (ExteriorSections.topToSections_eq gX d W x).symm)
  refine ⟨fun c₁ c₂ h => hb.1 ?_, fun x => ?_⟩
  · dsimp only at h ⊢
    rw [← hlin, ← hlin, h]
  · obtain ⟨c, hc⟩ := hb.2 (gX.topToSections d W x)
    refine ⟨c, hT.1 ?_⟩
    dsimp only at hc ⊢
    rw [hlin]
    exact hc
end

end Src_DotTwoNeronPort180

section Src_DotTwoNeronPort276

section ProofImplementation

open AlgebraicGeometry.Scheme.Hom (le_preimage_top)

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace exists_appTop_pullback_map_eq_appTop_pullback_fst_of_isProper

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

universe u

open AlgebraicGeometry.ClosedBaseChangeLifts

noncomputable section

namespace SolML0C

variable {A : Type u} [CommRing A] {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A))

section Cover

variable [CompactSpace P]

noncomputable def cover (P : Scheme.{u}) [CompactSpace P] : P.OrderedAffineCover :=
  let 𝒰 := P.affineCover.finiteSubcover
  let : LinearOrder 𝒰.I₀ :=
    LinearOrder.lift' (Fintype.equivFin 𝒰.I₀) (Fintype.equivFin 𝒰.I₀).injective
  { ι := 𝒰.I₀
    U := fun i => (𝒰.f i).opensRange
    isAffineOpen := fun i => isAffineOpen_opensRange (𝒰.f i)
    iSup_eq_top := 𝒰.iSup_opensRange }

end Cover

section H0

variable (K : P.OrderedAffineCover)

def vtx (i : K.ι) : K.Idx 0 := ⟨fun _ => i, fun a b h => absurd h (by
  have : a = b := (Fin.eq_zero a).trans (Fin.eq_zero b).symm
  subst a
  exact lt_irrefl b)⟩

lemma idx0_eq_vtx (s : K.Idx 0) : s = vtx K (s.1 0) := by
  apply Subtype.ext
  funext k
  have hk : k = 0 := Fin.eq_zero k
  subst hk; rfl

def edge {i j : K.ι} (h : i < j) : K.Idx 1 :=
  ⟨![i, j], Fin.strictMono_iff_lt_succ.mpr (fun k => by
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    exact h)⟩

lemma face_edge_zero {i j : K.ι} (h : i < j) : K.face (edge K h) 0 = vtx K j := by
  apply Subtype.ext; funext k
  have hk : k = 0 := Fin.eq_zero k
  subst hk
  change (![i, j] : Fin 2 → K.ι) ((0 : Fin 2).succAbove 0) = j
  exact congrArg (![i, j] : Fin 2 → K.ι) (Fin.succAbove_zero_apply (0 : Fin 1))

lemma face_edge_one {i j : K.ι} (h : i < j) : K.face (edge K h) 1 = vtx K i := by
  apply Subtype.ext; funext k
  have hk : k = 0 := Fin.eq_zero k
  subst hk
  change (![i, j] : Fin 2 → K.ι) ((Fin.last 1).succAbove 0) = i
  exact congrArg (![i, j] : Fin 2 → K.ι) (Fin.succAbove_last_apply (0 : Fin 1))

lemma inter_edge_le_left {i j : K.ι} (h : i < j) : K.inter (edge K h) ≤ K.inter (vtx K i) :=
  le_iInf fun _ => (K.inter_le (edge K h) 0).trans (le_of_eq rfl)

lemma inter_edge_le_right {i j : K.ι} (h : i < j) : K.inter (edge K h) ≤ K.inter (vtx K j) :=
  le_iInf fun _ => (K.inter_le (edge K h) 1).trans (le_of_eq rfl)

lemma inf_vtx_le_inter_edge {i j : K.ι} (h : i < j) :
    K.inter (vtx K i) ⊓ K.inter (vtx K j) ≤ K.inter (edge K h) := by
  refine le_iInf fun k => ?_
  fin_cases k
  · exact inf_le_left.trans ((K.inter_le (vtx K i) 0).trans (le_of_eq rfl))
  · exact inf_le_right.trans ((K.inter_le (vtx K j) 0).trans (le_of_eq rfl))

lemma U_le_inter_vtx (i : K.ι) : K.U i ≤ K.inter (vtx K i) := le_iInf fun _ => le_rfl

lemma iSup_inter_vtx : (⊤ : P.Opens) ≤ ⨆ i, K.inter (vtx K i) := by
  rw [← K.iSup_eq_top]
  exact iSup_mono fun i => U_le_inter_vtx K i

noncomputable def toCochain :
    (OModulePresheaf.unit q).obj ⊤ →ₗ[A] (OModulePresheaf.unit q).cochain K 0 :=
  LinearMap.pi fun s => (OModulePresheaf.unit q).res (le_top : K.inter s ≤ ⊤)

lemma toCochain_apply (x : (OModulePresheaf.unit q).obj ⊤) (s : K.Idx 0) :
    toCochain q K x s = (OModulePresheaf.unit q).res (le_top : K.inter s ≤ ⊤) x := rfl

lemma d_toCochain (x : (OModulePresheaf.unit q).obj ⊤) :
    (OModulePresheaf.unit q).d K 0 (toCochain q K x) = 0 := by
  funext s
  rw [OModulePresheaf.d_apply]
  simp only [toCochain_apply, OModulePresheaf.res_res, Pi.zero_apply]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
    neg_one_smul, add_neg_cancel]

lemma range_toCochain_le : LinearMap.range (toCochain q K) ≤ (OModulePresheaf.unit q).H0 K := by
  rintro _ ⟨x, rfl⟩
  exact d_toCochain q K x

lemma toCochain_injective : Function.Injective (toCochain q K) := by
  intro x y hxy
  refine P.sheaf.eq_of_locally_eq' (fun i => K.inter (vtx K i)) ⊤ (fun i => homOfLE le_top)
    (iSup_inter_vtx K) x y fun i => ?_
  exact congr_fun hxy (vtx K i)

lemma toCochain_surjective (c : (OModulePresheaf.unit q).cochain K 0)
    (hc : (OModulePresheaf.unit q).d K 0 c = 0) : ∃ x, toCochain q K x = c := by
  let sf : ∀ i : K.ι, Γ(P, K.inter (vtx K i)) := fun i => c (vtx K i)
  have key : ∀ {i j : K.ι} (h : i < j),
      (P.presheaf.map (homOfLE (inter_edge_le_left K h)).op).hom (sf i) =
        (P.presheaf.map (homOfLE (inter_edge_le_right K h)).op).hom (sf j) := by
    intro i j h
    have := congr_fun hc (edge K h)
    rw [OModulePresheaf.d_apply, Fin.sum_univ_two] at this
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      Pi.zero_apply] at this
    rw [add_neg_eq_zero] at this
    have h0 := face_edge_zero K h
    have h1 := face_edge_one K h
    have e0 : ∀ (t : K.Idx 0) (ht : t = vtx K j) (le : K.inter (edge K h) ≤ K.inter t),
        (OModulePresheaf.unit q).res le (c t) =
          (P.presheaf.map (homOfLE (inter_edge_le_right K h)).op).hom (sf j) := by
      rintro t rfl le; rfl
    have e1 : ∀ (t : K.Idx 0) (ht : t = vtx K i) (le : K.inter (edge K h) ≤ K.inter t),
        (OModulePresheaf.unit q).res le (c t) =
          (P.presheaf.map (homOfLE (inter_edge_le_left K h)).op).hom (sf i) := by
      rintro t rfl le; rfl
    rw [e0 _ h0, e1 _ h1] at this
    exact this.symm
  have hcompat : TopCat.Presheaf.IsCompatible P.presheaf (fun i => K.inter (vtx K i)) sf := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have := congr_arg (P.presheaf.map (homOfLE (inf_vtx_le_inter_edge K hij)).op).hom (key hij)
      simp only [← CommRingCat.comp_apply, ← P.presheaf.map_comp] at this
      exact this
    · rfl
    · have := congr_arg (P.presheaf.map (homOfLE ((le_of_eq (inf_comm _ _)).trans
        (inf_vtx_le_inter_edge K hji))).op).hom (key hji)
      simp only [← CommRingCat.comp_apply, ← P.presheaf.map_comp] at this
      exact this.symm
  obtain ⟨x, hx, -⟩ := P.sheaf.existsUnique_gluing' (fun i => K.inter (vtx K i)) ⊤
    (fun i => homOfLE le_top) (iSup_inter_vtx K) sf hcompat
  refine ⟨x, funext fun s => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, s = vtx K i := ⟨_, idx0_eq_vtx K s⟩
  exact hx i

end H0

end SolML0C

end

noncomputable section

namespace SolML0

open SolML0C

variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
  {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q]

theorem main (n : ℕ) :
    ∃ c : ℕ, ∀ t :
      Γ(pullback q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + c))))), ⊤),
      ∃ a : Γ(P, ⊤),
        (pullback.map q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n))))
            q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + c)))))
            (𝟙 P) (Spec.map (CommRingCat.ofHom
              (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_add_right n c)))))
            (𝟙 _) (by rw [Category.id_comp, Category.comp_id]) (by
              rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
                Ideal.Quotient.factor_comp_mk])).appTop t =
          (pullback.fst q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n))))).appTop a := by
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace q
  have : IsAffineHom (pullback.diagonal (terminal.from P)) := by
    have : IsSeparated (terminal.from P) := by rw [← terminal.comp_from q]; infer_instance
    infer_instance
  let K := SolML0C.cover P
  obtain ⟨c, hc⟩ :=
    AlgebraicGeometry.OModulePresheaf.exists_d_eq_d_of_forall_d_mem_pow_of_isProper I q K n
  refine ⟨c, fun t => ?_⟩
  set τ : XI (A := CommRingCat.of A) q (I ^ n) ⟶ XI (A := CommRingCat.of A) q (I ^ (n + c)) :=
    pullback.map q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n))))
      q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + c)))))
      (𝟙 P) (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_add_right n c)))))
      (𝟙 _) (by rw [Category.id_comp, Category.comp_id]) (by
        rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          Ideal.Quotient.factor_comp_mk]) with hτdef
  have hτ : τ ≫ ι (A := CommRingCat.of A) q (I ^ (n + c)) =
      ι (A := CommRingCat.of A) q (I ^ n) := by
    rw [hτdef, ι, pullback.lift_fst, Category.comp_id]
  have haff : ∀ {i : ℕ} (s : K.Idx i), IsAffineOpen (K.inter s) := fun s =>
    IsAffineOpen.iInf fun j => K.isAffineOpen (s.1 j)
  choose w hw using fun s : K.Idx 0 =>
    LiftsAt.exists (A := CommRingCat.of A) q (I ^ (n + c)) (haff s) t
  let wc : (OModulePresheaf.unit q).cochain K 0 := w
  have hz : ∀ e : K.Idx 1, (OModulePresheaf.unit q).d K 0 wc e ∈
      Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        q.appLE ⊤ (K.inter e) (le_preimage_top q (K.inter e))).hom
        (I ^ (n + c)) := by
    intro e
    have h0 := (hw (K.face e 0)).restrict (A := CommRingCat.of A) q (K.inter_le_inter_face e 0)
    have h1 := (hw (K.face e 1)).restrict (A := CommRingCat.of A) q (K.inter_le_inter_face e 1)
    have h01 := h0.sub (A := CommRingCat.of A) q h1
    rw [sub_self] at h01
    have hmem := (LiftsAt.mem_iff_of_zero (A := CommRingCat.of A) q (haff e)).mp h01
    have hd : (OModulePresheaf.unit q).d K 0 wc e =
        P.presheaf.map (homOfLE (K.inter_le_inter_face e 0)).op (w (K.face e 0)) -
          P.presheaf.map (homOfLE (K.inter_le_inter_face e 1)).op (w (K.face e 1)) := by
      rw [OModulePresheaf.d_apply, Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
        sub_eq_add_neg]
      rfl
    rw [hd]
    exact hmem
  obtain ⟨w', hw'mem, hdw'⟩ := hc wc hz
  have hdv : (OModulePresheaf.unit q).d K 0 (wc - w') = 0 := by rw [map_sub, hdw', sub_self]
  obtain ⟨a, ha⟩ := SolML0C.toCochain_surjective q K (wc - w') hdv
  refine ⟨a, ?_⟩
  have hcov : ⨆ i, K.inter (SolML0C.vtx K i) = ⊤ := top_le_iff.mp (SolML0C.iSup_inter_vtx K)
  apply eq_of_forall_liftsAt_cover (A := CommRingCat.of A) q (I ^ n)
    (fun i => K.inter (SolML0C.vtx K i)) hcov
  intro i
  refine ⟨w (SolML0C.vtx K i), (hw _).trans_of (A := CommRingCat.of A) q τ hτ, ?_⟩
  have h1 := LiftsAt.of_appTop (A := CommRingCat.of A) q (I ^ n) (K.inter (SolML0C.vtx K i)) a
  have hres : P.presheaf.map (homOfLE le_top).op a =
      w (SolML0C.vtx K i) - (show Γ(P, K.inter (SolML0C.vtx K i)) from w' (SolML0C.vtx K i)) :=
    congr_fun ha (SolML0C.vtx K i)
  rw [hres] at h1
  refine (h1.sub_mem_iff (A := CommRingCat.of A) q (haff _)).mpr ?_
  rw [sub_sub_cancel_left]
  exact neg_mem (hw'mem _)

end SolML0

end

end exists_appTop_pullback_map_eq_appTop_pullback_fst_of_isProper
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
end ProofImplementation
section
open AlgebraicGeometry.Scheme.Hom (le_preimage_top)

open AlgebraicCurves
open AlgebraicCurves.Geometry
open AlgebraicCurves.Geometry.Schemes
open AlgebraicCurves.Geometry.Schemes.Proofs
open AlgebraicCurves.Geometry.Schemes.Proofs.exists_appTop_pullback_map_eq_appTop_pullback_fst_of_isProper
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

universe u

open AlgebraicGeometry.ClosedBaseChangeLifts

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem AlgebraicGeometry.exists_appTop_pullback_map_eq_appTop_pullback_fst_of_isProper
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q] (n : ℕ) :
    ∃ c : ℕ, ∀ t :
      Γ(pullback q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + c))))), ⊤),
      ∃ a : Γ(P, ⊤),
        (pullback.map q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n))))
            q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + c)))))
            (𝟙 P) (Spec.map (CommRingCat.ofHom
              (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_add_right n c)))))
            (𝟙 _) (by rw [Category.id_comp, Category.comp_id]) (by
              rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
                Ideal.Quotient.factor_comp_mk])).appTop t =
          (pullback.fst q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n))))).appTop a :=
  SolML0.main I q n
end

end Src_DotTwoNeronPort276

section Src_DotTwoNeronPort279

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs.finite_appTop_of_isProper_of_isNoetherianRing

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace SolH0F

variable {A : Type u} [CommRing A] {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A))

section Cover

variable [CompactSpace P]

noncomputable def cover (P : Scheme.{u}) [CompactSpace P] : P.OrderedAffineCover :=
  let 𝒰 := P.affineCover.finiteSubcover
  let : LinearOrder 𝒰.I₀ :=
    LinearOrder.lift' (Fintype.equivFin 𝒰.I₀) (Fintype.equivFin 𝒰.I₀).injective
  { ι := 𝒰.I₀
    U := fun i => (𝒰.f i).opensRange
    isAffineOpen := fun i => isAffineOpen_opensRange (𝒰.f i)
    iSup_eq_top := 𝒰.iSup_opensRange }

end Cover

section H0

variable (K : P.OrderedAffineCover)

def vtx (i : K.ι) : K.Idx 0 := ⟨fun _ => i, fun a b h => absurd h (by
  have : a = b := (Fin.eq_zero a).trans (Fin.eq_zero b).symm
  exact fun hab => (lt_irrefl b) (this ▸ hab))⟩

lemma idx0_eq_vtx (s : K.Idx 0) : s = vtx K (s.1 0) := by
  apply Subtype.ext
  funext k
  have hk : k = 0 := Fin.eq_zero k
  subst hk; rfl

def edge {i j : K.ι} (h : i < j) : K.Idx 1 :=
  ⟨![i, j], Fin.strictMono_iff_lt_succ.mpr (fun k => by
    have hk : k = 0 := Fin.eq_zero k
    subst hk; simpa using h)⟩

lemma face_edge_zero {i j : K.ι} (h : i < j) : K.face (edge K h) 0 = vtx K j := by
  apply Subtype.ext; funext k
  have hk : k = 0 := Fin.eq_zero k
  subst hk
  change (edge K h).1 ((0 : Fin 2).succAbove 0) = j
  rfl

lemma face_edge_one {i j : K.ι} (h : i < j) : K.face (edge K h) 1 = vtx K i := by
  apply Subtype.ext; funext k
  have hk : k = 0 := Fin.eq_zero k
  subst hk
  change (edge K h).1 ((1 : Fin 2).succAbove 0) = i
  rfl

lemma inter_edge_le_left {i j : K.ι} (h : i < j) : K.inter (edge K h) ≤ K.inter (vtx K i) :=
  le_iInf fun _ => (K.inter_le (edge K h) 0).trans (le_of_eq rfl)

lemma inter_edge_le_right {i j : K.ι} (h : i < j) : K.inter (edge K h) ≤ K.inter (vtx K j) :=
  le_iInf fun _ => (K.inter_le (edge K h) 1).trans (le_of_eq rfl)

lemma inf_vtx_le_inter_edge {i j : K.ι} (h : i < j) :
    K.inter (vtx K i) ⊓ K.inter (vtx K j) ≤ K.inter (edge K h) := by
  refine le_iInf fun k => ?_
  fin_cases k
  · exact inf_le_left.trans ((K.inter_le (vtx K i) 0).trans (le_of_eq rfl))
  · exact inf_le_right.trans ((K.inter_le (vtx K j) 0).trans (le_of_eq rfl))

lemma U_le_inter_vtx (i : K.ι) : K.U i ≤ K.inter (vtx K i) := le_iInf fun _ => le_rfl

lemma iSup_inter_vtx : (⊤ : P.Opens) ≤ ⨆ i, K.inter (vtx K i) := by
  rw [← K.iSup_eq_top]
  exact iSup_mono fun i => U_le_inter_vtx K i

noncomputable def toCochain : (OModulePresheaf.unit q).obj ⊤ →ₗ[A] (OModulePresheaf.unit q).cochain
  K 0 :=
  LinearMap.pi fun s => (OModulePresheaf.unit q).res (le_top : K.inter s ≤ ⊤)

lemma toCochain_apply (x : (OModulePresheaf.unit q).obj ⊤) (s : K.Idx 0) :
    toCochain q K x s = (OModulePresheaf.unit q).res (le_top : K.inter s ≤ ⊤) x := rfl

lemma d_toCochain (x : (OModulePresheaf.unit q).obj ⊤) :
    (OModulePresheaf.unit q).d K 0 (toCochain q K x) = 0 := by
  funext s
  rw [OModulePresheaf.d_apply]
  simp only [toCochain_apply, OModulePresheaf.res_res, Pi.zero_apply]
  rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
    neg_one_smul, add_neg_cancel]

lemma range_toCochain_le : LinearMap.range (toCochain q K) ≤ (OModulePresheaf.unit q).H0 K := by
  rintro _ ⟨x, rfl⟩
  exact d_toCochain q K x

lemma toCochain_injective : Function.Injective (toCochain q K) := by
  intro x y hxy
  refine P.sheaf.eq_of_locally_eq' (fun i => K.inter (vtx K i)) ⊤ (fun i => homOfLE le_top)
    (iSup_inter_vtx K) x y fun i => ?_
  exact congr_fun hxy (vtx K i)

lemma toCochain_surjective (c : (OModulePresheaf.unit q).cochain K 0)
    (hc : (OModulePresheaf.unit q).d K 0 c = 0) : ∃ x, toCochain q K x = c := by
  let sf : ∀ i : K.ι, Γ(P, K.inter (vtx K i)) := fun i => c (vtx K i)
  have key : ∀ {i j : K.ι} (h : i < j),
      (P.presheaf.map (homOfLE (inter_edge_le_left K h)).op).hom (sf i) =
        (P.presheaf.map (homOfLE (inter_edge_le_right K h)).op).hom (sf j) := by
    intro i j h
    have := congr_fun hc (edge K h)
    rw [OModulePresheaf.d_apply, Fin.sum_univ_two] at this
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      Pi.zero_apply] at this
    rw [add_neg_eq_zero] at this
    have h0 := face_edge_zero K h
    have h1 := face_edge_one K h
    have e0 : ∀ (t : K.Idx 0) (ht : t = vtx K j) (le : K.inter (edge K h) ≤ K.inter t),
        (OModulePresheaf.unit q).res le (c t) =
          (P.presheaf.map (homOfLE (inter_edge_le_right K h)).op).hom (sf j) := by
      rintro t rfl le; rfl
    have e1 : ∀ (t : K.Idx 0) (ht : t = vtx K i) (le : K.inter (edge K h) ≤ K.inter t),
        (OModulePresheaf.unit q).res le (c t) =
          (P.presheaf.map (homOfLE (inter_edge_le_left K h)).op).hom (sf i) := by
      rintro t rfl le; rfl
    rw [e0 _ h0, e1 _ h1] at this
    exact this.symm
  have hcompat : TopCat.Presheaf.IsCompatible P.presheaf (fun i => K.inter (vtx K i)) sf := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have := congr_arg (P.presheaf.map (homOfLE (inf_vtx_le_inter_edge K hij)).op).hom (key hij)
      simp only [← CommRingCat.comp_apply, ← P.presheaf.map_comp] at this
      exact this
    · rfl
    · have := congr_arg (P.presheaf.map (homOfLE ((le_of_eq (inf_comm _ _)).trans
        (inf_vtx_le_inter_edge K hji))).op).hom (key hji)
      simp only [← CommRingCat.comp_apply, ← P.presheaf.map_comp] at this
      exact this.symm
  obtain ⟨x, hx, -⟩ := P.sheaf.existsUnique_gluing' (fun i => K.inter (vtx K i)) ⊤
    (fun i => homOfLE le_top) (iSup_inter_vtx K) sf hcompat
  refine ⟨x, funext fun s => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, s = vtx K i := ⟨_, idx0_eq_vtx K s⟩
  exact hx i

noncomputable def globalEquivH0 :
    (OModulePresheaf.unit q).obj ⊤ ≃ₗ[A] (OModulePresheaf.unit q).H0 K :=
  LinearEquiv.ofBijective ((toCochain q K).codRestrict _ fun x => d_toCochain q K x)
    ⟨fun x y h => toCochain_injective q K (congr_arg Subtype.val h),
     fun ⟨c, hc⟩ => by
      obtain ⟨x, rfl⟩ := toCochain_surjective q K c hc
      exact ⟨x, rfl⟩⟩

end H0

theorem finite_appTop [IsNoetherianRing A] [IsProper q] : q.appTop.hom.Finite := by
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace q
  let K := cover P
  have hfin : Module.Finite A ((OModulePresheaf.unit q).H0 K) :=
    (AlgebraicGeometry.OModulePresheaf.cechFinite_unit_of_isProper q K).1
  have hΓ : Module.Finite A ((OModulePresheaf.unit q).obj ⊤) :=
    Module.Finite.equiv (globalEquivH0 q K).symm
  have h1 : ((Scheme.ΓSpecIso (.of A)).inv ≫ q.appLE ⊤ ⊤ le_top).hom.Finite := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom q ⊤
    exact hΓ
  have h2 : q.appLE ⊤ ⊤ le_top = q.appTop := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; rfl
  rw [h2] at h1
  exact RingHom.Finite.of_comp_finite h1

end SolH0F

end finite_appTop_of_isProper_of_isNoetherianRing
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
open AlgebraicCurves.Geometry.Schemes.Proofs.finite_appTop_of_isProper_of_isNoetherianRing
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe u

theorem AlgebraicGeometry.finite_appTop_of_isProper_of_isNoetherianRing
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q] :
    q.appTop.hom.Finite :=
  SolH0F.finite_appTop q
end

end Src_DotTwoNeronPort279

section Src_DotTwoTateFiniteCyclotomicDescentDraft

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Stacks.TorsionCount

namespace DotTwoMerel
universe u

theorem actual_geometric_tateCyclotomicRatioMod_descends
    {K Ω : Type u} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)} [IsProper f] [Smooth f]
    (L : GoodReductionJacobian.RelativeGroupLaw K f) (hc : L.IsCommutative)
    (l r d n : ℕ) [Fact l.Prime] [∀ j : ℕ, HasEnoughRootsOfUnity Ω (l ^ j)]
    (b : Module.Basis (Fin r) ℤ_[l] (TateModule l (L.AlgPoints hc Ω)))
    (hcard : ∀ j : ℕ, Nat.card (tors (L.AlgPoints hc Ω) (l ^ j)) = (l ^ j) ^ r) :
    ∃ E : FiniteGaloisIntermediateField K Ω, ∃ δ : (E ≃ₐ[K] E) →* (ZMod (l ^ n))ˣ,
      δ.comp (AlgEquiv.restrictNormalHom E : (Ω ≃ₐ[K] Ω) →* (E ≃ₐ[K] E)) = tateCyclotomicRatioMod (K := K) (Ω := Ω) b d n := by
  classical
  have hn : l ^ n ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  let m : ℕ+ := ⟨l ^ n, Nat.pos_of_ne_zero hn⟩
  have hm : IsUnit ((m : ℕ) : K) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)
  obtain ⟨E₀, hE₀⟩ := exists_finiteGalois_fixing_torsion_level (Ω := Ω) L hc m hm
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω (l ^ n)
  letI : Finite ({ζ} : Set Ω) := (Set.finite_singleton ζ).to_subtype
  let E₁ := FiniteGaloisIntermediateField.adjoin K ({ζ} : Set Ω)
  let E := E₀ ⊔ E₁
  have h₀ : E₀.toIntermediateField ≤ E.toIntermediateField :=
    (FiniteGaloisIntermediateField.le_iff E₀ E).mp le_sup_left
  have h₁ : E₁.toIntermediateField ≤ E.toIntermediateField :=
    (FiniteGaloisIntermediateField.le_iff E₁ E).mp le_sup_right
  have hζE₁ : ζ ∈ E₁.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin K _ (by simp)
  refine ⟨E, exists_tateCyclotomicRatioMod_descend b hcard d n E.toIntermediateField ?_ hζ (h₁ hζE₁)⟩
  intro σ hσ x
  have hx : (l ^ n) • (x : L.AlgPoints hc Ω) = 0 := mem_tors.mp x.2
  exact hE₀ σ (IntermediateField.fixingSubgroup_le h₀ hσ) ⟨x.1, hx⟩

theorem tateDetBasis_eq_cyclotomic_of_cofinite_descended_ratios
    {K Ω M : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    [AddCommGroup M] [DistribMulAction (Ω ≃ₐ[K] Ω) M]
    (l r d : ℕ) [Fact l.Prime]
    (b : Module.Basis (Fin r) ℤ_[l] (TateModule l M))
    (h : ∀ n : ℕ, ∃ E : FiniteGaloisIntermediateField K Ω,
      letI : NumberField E := NumberField.of_module_finite K E
      ∃ δ : (E ≃ₐ[K] E) →* (ZMod (l ^ n))ˣ,
        ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
          δ.comp (AlgEquiv.restrictNormalHom E : (Ω ≃ₐ[K] Ω) →* (E ≃ₐ[K] E)) = tateCyclotomicRatioMod (K := K) (Ω := Ω) b d n ∧
          ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 K) ∉ S → δ (numberFieldArithFrobAt K E w) = 1) :
    tateDetBasis (G := Ω ≃ₐ[K] Ω) b = (galCyclotomic K Ω l) ^ d := by
  apply tateDetBasis_eq_cyclotomic_of_forall_ratioMod_eq_one b d
  intro n
  obtain ⟨E, δ, S, hcomp, hfrob⟩ := h n
  letI : NumberField E := NumberField.of_module_finite K E
  have hδ := finite_ratio_eq_one_of_cofinite_frob K E (ZMod (l ^ n))ˣ δ S hfrob
  rw [← hcomp, hδ]
  rfl

end DotTwoMerel

end Src_DotTwoTateFiniteCyclotomicDescentDraft

section Src_DotTwoTorusProperTrivial

open AlgebraicGeometry AlgebraicGeometry.GroupSchemes
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj BigOperators

namespace DotTwoMerel
universe u

theorem splitTorus_proper_terminal_point_eq_one {k : Type u} [Field k]
    (A : CommGrp (Over (Spec (CommRingCat.of k)))) [IsProper A.X.hom] {n : ℕ}
    (g : splitTorus k n ⟶ A)
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ (splitTorus k n).X) :
    x ≫ g.hom.hom.hom = 1 := by
  let t := algebraTest (k := k) k
  let G := relativeGroupLawOfBundledCommGrp A
  let _ := relativePointCommGroup G (relativeGroupLawOfBundledCommGrp_comm A) t
  let m := splitTorus_tupleMap A g k
  let e := splitTorusAffinePointEquiv k k n
  have ht : t = 𝟙 (Spec (CommRingCat.of k)) := algebraTest_id k
  let i : Over.mk t ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
    Over.homMk (𝟙 _) ((Category.id_comp _).trans ht.symm)
  let y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ (splitTorus k n).X := i ≫ x
  let u := e y
  have hm : m u = 1 := splitTorus_tupleMap_eq_one A g u
  have hleft := congrArg Subtype.val hm
  change (e.symm u ≫ g.hom.hom.hom).left = (1 : Over.mk t ⟶ A.X).left at hleft
  have hy : (y ≫ g.hom.hom.hom).left = (1 : Over.mk t ⟶ A.X).left :=
    (congrArg (fun z : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ (splitTorus k n).X =>
      (z ≫ g.hom.hom.hom).left) (e.symm_apply_apply y)).symm.trans hleft
  apply Over.OverMorphism.ext
  have hy' : i ≫ (x ≫ g.hom.hom.hom) = (1 : Over.mk t ⟶ A.X) := by
    rw [← Category.assoc]
    exact Over.OverMorphism.ext hy
  have hi : i ≫ (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A.X) = (1 : Over.mk t ⟶ A.X) :=
    MonObj.comp_one i
  have he := congrArg Over.Hom.left (hy'.trans hi.symm)
  change (𝟙 (Spec (CommRingCat.of k))) ≫ (x ≫ g.hom.hom.hom).left =
    (𝟙 (Spec (CommRingCat.of k))) ≫ (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A.X).left at he
  simpa only [Category.id_comp] using he

theorem torus_proper_hom_trivial {k : Type u} [Field k] :
    TorusProperHomTrivial (K := k) :=
  fun T A ht hp f => by
    let _ := ht
    let _ := hp
    exact torus_proper_trivial_of_split_terminal_points
      (by
        intro l _ A hp n g x
        let _ := hp
        exact splitTorus_proper_terminal_point_eq_one A g x) T A f

end DotTwoMerel

end Src_DotTwoTorusProperTrivial
