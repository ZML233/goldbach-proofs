import Conjectures.Erdos.MerelFrobeniusEtale
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Conjectures.Erdos.MerelMaximalWeil.M008
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M021
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M023
import Conjectures.Erdos.MerelMaximalWeil.M026
import Conjectures.Erdos.MerelMaximalWeil.M027
import Conjectures.Erdos.MerelMaximalWeil.M030
import Conjectures.Erdos.MerelMaximalWeil.M031
import Conjectures.Erdos.MerelMaximalWeil.M032
import Conjectures.Erdos.MerelMaximalWeil.M033
import Conjectures.Erdos.MerelMaximalWeil.M034

section Src_DotTwoCharZeroFieldFormDraft

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MerelFD.Intersection MerelFD.Seesaw MerelFD.Polarization MerelFD.Cube

namespace DotTwoMerel.CharZeroRank
open DotTwoQuadraticCoefficient

universe u
noncomputable section

theorem charZeroFieldForm {K : Type} [Field K] [CharZero K]
    {A : Over (Spec (.of K))} [IsProper A.hom] [Smooth A.hom] [GeometricallyConnected A.hom]
    (G : PointLaw A) {g : ℕ} (hdim : topologicalKrullDim A.left = g) (y : A.left)
    (hUFD : let k := Spec.algebraMap K (AlgebraicClosure K)
      ∀ x : ((Over.pullback k).obj A).left,
        UniqueFactorizationMonoid (((Over.pullback k).obj A).left.presheaf.stalk x)) :
    let _ := G.group A
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W) (D : (A ⟶ A) → W)
      (T : (Fin g → W) →ₘₗ[ℚ] ℚ),
      T (fun _ => D (𝟙 A)) ≠ 0 ∧ D 0 = 0 ∧ (∀ f, D (-f) = D f) ∧
      (∀ f h, D (f + h) + D (f - h) = D f + D f + (D h + D h)) ∧
      (∀ f : A ⟶ A, IsFinite f.left ∧ Etale f.left →
        T (fun _ => D f) / T (fun _ => D (𝟙 A)) = (f.left.finrank y : ℚ)) := by
  let Ω := AlgebraicClosure K
  let k := Spec.algebraMap K Ω
  let Y := (Over.pullback k).obj A
  let P := baseChangeLaw G k
  have : GeometricallyReduced A.hom := AlgebraicCurves.Geometry.Schemes.Proofs.Smooth_isReduced_of_isReduced_of_isLocallyNoetherian.REDsol.geometricallyReduced_of_smooth A.hom
  have : IsIntegral Y.left := group_family_integral G k
  have : IsProper Y.hom := baseChange_proper k A
  have : GeometricallyConnected Y.hom := inferInstanceAs (GeometricallyConnected (pullback.snd A.hom k))
  have : GeometricallyReduced Y.hom := inferInstanceAs (GeometricallyReduced (pullback.snd A.hom k))
  let _ := G.group A
  let _ := P.group Y
  obtain ⟨E, L, hs, hb⟩ := symmetric_seed_of_ufd P hUFD
  have hm (a b c : Y ⟶ Y) : Trivial (mixedLine P L a b c) := cube_symmetric P L E hs a b c
  obtain ⟨m, hme, ⟨hp⟩, hpar⟩ := DotTwoFullPolarization.fullSystem P L E hs hb hm (𝟙 A)
    (baseChangeHom G k A) ((Over.pullback k).map_id A)
  obtain ⟨W, hW, hQ, D, T, hn, h0, hs', hquad, hd⟩ :=
    DotTwoFullPolarization.fullForm P (dim_baseChange_eq Ω (A := A) hdim) (𝟙 A)
      (fun f : A ⟶ A => (Over.pullback k).map f) m hp hpar
  refine ⟨W, hW, hQ, D, T, hn, h0, hs', hquad, ?_⟩
  rintro f ⟨hf, het⟩
  obtain ⟨hfin, hflat, hsurj, hr⟩ := baseChange_endomorphism k f
  let z := Classical.choice (inferInstance : Nonempty Y.left)
  exact (hd f hfin hflat hsurj z).trans (congrArg Nat.cast (hr y z))

theorem charZero_nsmul_finrank_of_ufd {K : Type} [Field K] [CharZero K]
    {A : Over (Spec (.of K))} [IsProper A.hom] [Smooth A.hom] [GeometricallyConnected A.hom]
    (G : PointLaw A) {g : ℕ} (hdim : topologicalKrullDim A.left = g) (y : A.left)
    (hUFD : let k := Spec.algebraMap K (AlgebraicClosure K)
      ∀ x : ((Over.pullback k).obj A).left,
        UniqueFactorizationMonoid (((Over.pullback k).obj A).left.presheaf.stalk x)) (n : ℕ) :
    let _ := G.group A
    let f : A ⟶ A := n • 𝟙 A
    IsFinite f.left ∧ Etale f.left → f.left.finrank y = n ^ (2*g) := by
  let _ := G.group A
  let f : A ⟶ A := n • 𝟙 A
  change (IsFinite f.left ∧ Etale f.left) → _
  intro hf
  obtain ⟨W, hW, hQ, D, T, hn, h0, he, hp, hGeom⟩ := charZeroFieldForm G hdim y hUFD
  letI := hW
  letI := hQ
  have hScale : D f = (n : ℚ) ^ 2 • D (𝟙 A) := by
    have hs := quadratic_sum_zsmul D h0 he hp (fun _ : Unit => (𝟙 A : A ⟶ A))
      (fun _ : Unit => (n : ℤ))
    simpa only [f, Fintype.sum_prod_type, Fintype.sum_unique, quarterPolar_self D h0 hp,
      pow_two, natCast_zsmul, Int.cast_natCast] using hs
  have hd := hGeom f hf
  rw [hScale, T.map_smul_univ] at hd
  simp only [RingHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← pow_mul, mul_div_cancel_right₀ _ hn] at hd
  exact_mod_cast hd.symm

end
end DotTwoMerel.CharZeroRank

end Src_DotTwoCharZeroFieldFormDraft

section Src_DotTwoChevalleyPort039

section ProofImplementation

open CategoryTheory
open AlgebraicGeometry
open AlgebraicCurve

universe u

open scoped AlgebraicCurve

namespace AlgebraicCurve

theorem baseToFunctionField_apply_eq_algebraMap_stalk
    {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K)) [IsIntegral C]
    (x : C) (a : K) :
    baseToFunctionField c a =
      algebraMap (C.presheaf.stalk x) C.functionField
        ((C.presheaf.germ ⊤ x trivial).hom (c.appTop.hom ((Scheme.ΓSpecIso
          (CommRingCat.of K)).inv.hom a))) := by
  have key : ∀ s : Γ(C, ⊤), (C.presheaf.germ ⊤ (genericPoint C) trivial).hom s =
      algebraMap (C.presheaf.stalk x) C.functionField ((C.presheaf.germ ⊤ x trivial).hom s) := by
    intro s
    simp_rw [RingHom.algebraMap_toAlgebra]
    exact (TopCat.Presheaf.germ_stalkSpecializes_apply C.presheaf
      (U := ⊤) (y := x) (x := genericPoint C) trivial
      ((genericPoint_spec C).specializes trivial) s).symm
  simp only [baseToFunctionField, RingHom.coe_comp, Function.comp_apply]
  exact key _

end AlgebraicCurve

namespace AlgebraicCurves.Places.Proofs.Exists_place_range_stalk_eq

end Exists_place_range_stalk_eq
end Proofs
end Places
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Places AlgebraicCurves.Places.Proofs AlgebraicCurves.Places.Proofs.Exists_place_range_stalk_eq
theorem AlgebraicCurve.exists_place_range_stalk_eq
    {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [SmoothOfRelativeDimension 1 c]
    (x : C) (hx : IsClosed ({x} : Set C)) :
    let := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    ∃ v : AlgebraicCurve.Place K C.functionField,
      (algebraMap (C.presheaf.stalk x) C.functionField).range = v.toValuationSubring.toSubring := by
  let hk := (baseToFunctionField c).toAlgebra
  have hdvr : IsDiscreteValuationRing (C.presheaf.stalk x) :=
    AlgebraicGeometry.SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c x hx
  set O := C.presheaf.stalk x with hO
  set F := C.functionField with hF
  let A : ValuationSubring F := (ValuationRing.valuation O F).valuationSubring
  have hA : (algebraMap O F).range = A.toSubring := by
    ext f
    change f ∈ (algebraMap O F).range ↔ f ∈ (ValuationRing.valuation O F).integer
    rw [ValuationRing.range_algebraMap_eq]
  have hmemA : ∀ f : F, f ∈ A ↔ ∃ a : O, algebraMap O F a = f := fun f =>
    ValuationRing.mem_integer_iff O F f
  have hinj : Function.Injective (algebraMap O F) := IsFractionRing.injective O F
  let e : O ≃+* A :=
    RingEquiv.ofBijective
      ((algebraMap O F).codRestrict A.toSubring fun a => by
        rw [← hA]; exact ⟨a, rfl⟩)
      ⟨fun a b hab => hinj (congrArg Subtype.val hab),
        fun ⟨f, hf⟩ => by
          obtain ⟨a, rfl⟩ := (hmemA f).mp hf
          exact ⟨a, rfl⟩⟩
  refine ⟨⟨A, ?_, ?_, ?_⟩, hA⟩
  · intro a
    rw [hmemA]
    exact ⟨_, (baseToFunctionField_apply_eq_algebraMap_stalk c x a).symm⟩
  · intro htop
    apply IsDiscreteValuationRing.not_isField O
    have hsurj : Function.Surjective (algebraMap O F) := by
      intro f
      have hf : f ∈ A := by rw [htop]; trivial
      exact (hmemA f).mp hf
    exact (RingEquiv.ofBijective (algebraMap O F) ⟨hinj, hsurj⟩).toMulEquiv.isField
      (Field.toIsField F)
  · exact IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
end
end ProofImplementation

end Src_DotTwoChevalleyPort039

section Src_DotTwoChevalleyQuotientDimensionDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace DotTwoMerel.MarkedChevalleyActionDraft.ActualChevalley

universe u
variable {k : Type u} [Field k] {G : CG k} (E : ActualChevalley G)

theorem quotientDim_lt {g : ℕ} (hG : topologicalKrullDim G.X.left ≤ (g : WithBot ℕ∞)) :
    topologicalKrullDim E.quotient.X.left < (g : WithBot ℕ∞) := by
  let q := carrierMap E.projection
  let _ : SmoothOfRelativeDimension E.h q.left := E.projection_dim
  let _ : SmoothOfRelativeDimension E.a E.quotient.X.hom := E.quotient_dim
  let _ : SmoothOfRelativeDimension (E.h + E.a) G.X.hom := by
    rw [← Over.w q]
    infer_instance
  let _ : Nonempty G.X.left :=
    ⟨(1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X).left (IsLocalRing.closedPoint k)⟩
  have h₁ : (↑(E.h + E.a) : WithBot ℕ∞) ≤ (g : WithBot ℕ∞) :=
    (SmoothOfRelativeDimension.le_topologicalKrullDim G.X.hom (E.h + E.a)).trans hG
  have h₂ : E.h + E.a ≤ g := by exact_mod_cast h₁
  have h₃ : E.a < g := by have := E.positive; omega
  exact (SmoothOfRelativeDimension.topologicalKrullDim_le E.quotient.X.hom E.a).trans_lt
    (by exact_mod_cast h₃)

end DotTwoMerel.MarkedChevalleyActionDraft.ActualChevalley

end Src_DotTwoChevalleyQuotientDimensionDraft

section Src_DotTwoCommonTateFixedDraft

namespace DotTwoMerel

theorem exists_nativeTate_ker_eq_common_fixed
    {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (l : ℕ) [Fact l.Prime]
    (h1 : ∀ (g : G) (x : A), l • x = 0 → g • x = x)
    (hC : ∀ n : ℕ, IsCyclic (levelTorsPerm G A (l ^ n)).range) :
    ∃ s : G, ∀ x : TateModule l A,
      x ∈ (nativeTateAction l G A s - 1).ker ↔
        ∀ g : G, nativeTateAction l G A g x = x := by
  obtain ⟨s, hs⟩ := exists_common_levelTorsion_fixed_generator l h1 hC
  refine ⟨s, ?_⟩
  intro x
  constructor
  · intro hx g
    have hx' : nativeTateAction l G A s x = x := by
      have h := LinearMap.mem_ker.mp hx
      change nativeTateAction l G A s x - x = 0 at h
      exact sub_eq_zero.mp h
    apply Subtype.ext
    funext n
    have hn : l ^ n • (x : ℕ → A) n = 0 := by
      simpa only [natCast_zsmul] using TateModule.torsion x n
    have hsn : s • (x : ℕ → A) n = (x : ℕ → A) n :=
      congrArg (fun y : TateModule l A => (y : ℕ → A) n) hx'
    exact hs n ((x : ℕ → A) n) hn hsn g
  · intro hx
    apply LinearMap.mem_ker.mpr
    change nativeTateAction l G A s x - x = 0
    exact sub_eq_zero.mpr (hx s)

end DotTwoMerel

end Src_DotTwoCommonTateFixedDraft

section Src_DotTwoEndRingRank

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct BigOperators

namespace DotTwoMerel
universe v u

section
variable {C : Type u} [Category.{v} C] {B X : C} [HasBinaryProduct B X]
variable (J : ∀ T : C, AddCommGroup (T ⟶ X))
variable (hn : ∀ (T U : C) (a : T ⟶ U) (x y : U ⟶ X),
  a ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (a ≫ x) (a ≫ y))

noncomputable def naturalEndUniversalEvaluation :
    let _ := J (B ⨯ X)
    ↥(naturalAdditiveEndSubring (B := B) J hn) →+ ((B ⨯ X) ⟶ X) := by
  let _ := J (B ⨯ X)
  exact {
    toFun := fun e => e.1 prod.snd
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

theorem naturalEndUniversalEvaluation_injective :
    Function.Injective (naturalEndUniversalEvaluation (B := B) J hn) := by
  let _ := J (B ⨯ X)
  intro a b h
  obtain ⟨F, hF⟩ := (naturalAdditiveEndEquiv (B := B) J hn).surjective a
  obtain ⟨G, hG⟩ := (naturalAdditiveEndEquiv (B := B) J hn).surjective b
  rw [← hF, ← hG] at h ⊢
  apply congrArg (naturalAdditiveEndEquiv (B := B) J hn)
  apply Subtype.ext
  apply (naturalPointFamilyEquiv B X).injective
  exact h

theorem naturalEndRing_rationalRank_of_frozen_tests (n : ℕ)
    (h : ∀ j : ℕ, (∃ F : Fin j → NaturalAdditivePointFamily B X J,
      ∀ c : Fin j → ℤ, (∀ T : C, ∀ (p : T ⟶ B) (x : T ⟶ X), let _ := J T
        (∑ i, c i • (F i).1.1 T p x) = 0) → ∀ i, c i = 0) ↔ j ≤ n) :
    let _ := J (B ⨯ X)
    let M := ↥(naturalAdditiveEndSubring (B := B) J hn)
    Module.rank ℚ (ℚ ⊗[ℤ] M) = (n : Cardinal) ∧ Module.finrank ℚ (ℚ ⊗[ℤ] M) = n := by
  let _ := J (B ⨯ X)
  let M := ↥(naturalAdditiveEndSubring (B := B) J hn)
  let e := naturalAdditiveEndEquiv (B := B) J hn
  let ev := (naturalEndUniversalEvaluation (B := B) J hn).toIntLinearMap
  apply MerelRationalRank.rankRatTensor_eq_of_evaluation_tests ev
    (naturalEndUniversalEvaluation_injective (B := B) J hn)
  intro j
  rw [← h j]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨fun i => e.symm (v i), fun c hc => hv c ?_⟩
    have hs := (natural_point_family_relation_iff_universal B X J hn
      (fun i => (e.symm (v i)).1) c).mp hc
    have hh (i : Fin j) : ev (v i) = naturalPointFamilyEquiv B X (e.symm (v i)).1 := by
      conv_lhs => rw [← e.apply_symm_apply (v i)]
      rfl
    simpa only [hh] using hs
  · rintro ⟨F, hF⟩
    refine ⟨fun i => e (F i), fun c hc => hF c ?_⟩
    apply (natural_point_family_relation_iff_universal B X J hn
      (fun i => (F i).1) c).mpr
    exact hc

end
end DotTwoMerel

end Src_DotTwoEndRingRank

section Src_DotTwoFiniteFieldSchemeFrobeniusDraft

open AlgebraicGeometry CategoryTheory

namespace DotTwoMerel

theorem exists_finiteFieldFrobeniusOnPoints
    {k : Type} [Field k] [Fintype k] (X : Over (Spec (CommRingCat.of k))) :
    ∃ F : X ⟶ X, FrobLocal.FrobOnPoints F ∧ FiniteFieldSchemePowerRule F := by
  obtain ⟨F, hF⟩ := exists_finiteFieldSchemeFrobenius_of_power X
  refine ⟨F, ?_, hF⟩
  exact fun x =>
    hF (AlgebraicClosure k) (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)).toRingHom
      (fun _ => rfl) x.left

end DotTwoMerel

end Src_DotTwoFiniteFieldSchemeFrobeniusDraft

section Src_DotTwoFlatKernelSpectralDataDraft

open Polynomial
open scoped TensorProduct
namespace DotTwoMerel

theorem flatBaseChange_kernel_det_rank
    {K E V : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (U : Module.End K V) (F : V ≃ₗ[K] V)
    (hF : U.ker ≤ U.ker.comap F.toLinearMap)
    (q g d : ℕ) (hDetF : F.toLinearMap.det = (q : K) ^ g)
    (hDetK : (F.toLinearMap.restrict (p := U.ker) (q := U.ker) (fun _ hx => hF hx)).det = (q : K) ^ d)
    (hDimV : Module.finrank K V = 2 * g) (hDimK : Module.finrank K U.ker = 2 * d) :
    let UE : Module.End E (E ⊗[K] V) := U.baseChange E
    let FE : (E ⊗[K] V) ≃ₗ[E] (E ⊗[K] V) := F.baseChange K E V V
    ∀ hFE : UE.ker ≤ UE.ker.comap FE.toLinearMap,
      FE.toLinearMap.det = (q : E) ^ g ∧
      LinearMap.det (A := E) (M := ↥UE.ker) (FE.toLinearMap.restrict (p := UE.ker) (q := UE.ker) (fun _ hx => hFE hx)) = (q : E) ^ d ∧
      Module.finrank E (E ⊗[K] V) = 2 * g ∧ Module.finrank E UE.ker = 2 * d := by
  intro UE FE hFE
  obtain ⟨e, hCE⟩ := exists_flat_baseChange_kernel_conj (E := E) U F hF hFE
  let A : Module.End K ↥U.ker := F.toLinearMap.restrict (p := U.ker) (q := U.ker) (fun _ hx => hF hx)
  let AE : Module.End E ↥UE.ker := FE.toLinearMap.restrict (p := UE.ker) (q := UE.ker) (fun _ hx => hFE hx)
  change e.conj (A.baseChange E) = AE at hCE
  have hDetFE : FE.toLinearMap.det = (q : E) ^ g := by
    change (F.toLinearMap.baseChange E).det = _
    rw [LinearMap.det_baseChange, hDetF, map_pow, map_natCast]
  let δE : (Module.End E ↥UE.ker) →* E := LinearMap.det (A := E) (M := ↥UE.ker)
  have hDetKE : δE AE = (q : E) ^ d := by
    calc
      δE AE = δE (e.conj (A.baseChange E)) := congrArg δE hCE.symm
      _ = LinearMap.det (A := E) (M := E ⊗[K] ↥U.ker) (A.baseChange E) :=
        by
          change LinearMap.det (A := E) (M := ↥UE.ker)
            ((e.toLinearMap.comp (A.baseChange E)).comp e.symm.toLinearMap) = _
          exact LinearMap.det_conj (N := ↥UE.ker) (A.baseChange E) e
      _ = algebraMap K E (LinearMap.det (A := K) (M := ↥U.ker) A) := LinearMap.det_baseChange A
      _ = _ := by
        change algebraMap K E (F.toLinearMap.restrict (p := U.ker) (q := U.ker) (fun _ hx => hF hx)).det = _
        rw [hDetK, map_pow, map_natCast]
  have hDimVE : Module.finrank E (E ⊗[K] V) = 2 * g := by
    rw [Module.finrank_baseChange, hDimV]
  have hDimKE : Module.finrank E UE.ker = 2 * d := by
    exact e.finrank_eq.symm.trans (Module.finrank_baseChange.trans hDimK)
  exact ⟨hDetFE, hDetKE, hDimVE, hDimKE⟩

end DotTwoMerel

end Src_DotTwoFlatKernelSpectralDataDraft

section Src_DotTwoGLCoordinateDraft

open AlgebraicGeometry
open scoped BigOperators TensorProduct

namespace DotTwoMerel
noncomputable section
universe u

abbrev MatrixCoordinatePolynomial (k : Type u) [CommRing k] (n : ℕ) :=
  MvPolynomial (Fin n × Fin n) k

def glUniversalMatrix (k : Type u) [CommRing k] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MatrixCoordinatePolynomial k n) :=
  fun i j => MvPolynomial.X (i,j)

def glUniversalDet (k : Type u) [CommRing k] (n : ℕ) : MatrixCoordinatePolynomial k n :=
  (glUniversalMatrix k n).det

abbrev GLCoordinate (k : Type u) [CommRing k] (n : ℕ) :=
  Localization.Away (glUniversalDet k n)

theorem coalgebraCoefficient_det_isUnit
    {k A : Type u} [CommRing k] [CommRing A] [HopfAlgebra k A] {n : ℕ}
    (a : Matrix (Fin n) (Fin n) A)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (a i j) = ∑ l, a i l ⊗ₜ[k] a l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (a i j) = if i = j then 1 else 0) :
    IsUnit a.det := by
  let b : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => HopfAlgebra.antipode k (a i j)
  have hm : a * b = 1 := by
    apply Matrix.ext
    intro i j
    have h := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) (a i j)
    rw [hΔ i j] at h
    calc
      (a * b) i j = ∑ l, a i l * HopfAlgebra.antipode k (a l j) := Matrix.mul_apply
      _ = (if i = j then (1 : A) else 0) := by
        simpa only [map_sum, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
          hε i j, apply_ite, map_one, map_zero] using h
      _ = (1 : Matrix (Fin n) (Fin n) A) i j := Matrix.one_apply.symm
  exact isUnit_iff_exists_inv.mpr ⟨b.det, by rw [← Matrix.det_mul, hm, Matrix.det_one]⟩

theorem exists_surjective_glCoordinateHom
    {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {n : ℕ}
    (a : Matrix (Fin n) (Fin n) A) (ha : IsUnit a.det)
    (hgen : Algebra.adjoin k (Set.range (Function.uncurry a)) = ⊤) :
    ∃ F : GLCoordinate k n →+* A,
      Function.Surjective F ∧
      (∀ i j, F (algebraMap (MatrixCoordinatePolynomial k n) (GLCoordinate k n)
        (MvPolynomial.X (i,j))) = a i j) ∧
      ∀ c : k, F (algebraMap (MatrixCoordinatePolynomial k n) (GLCoordinate k n)
        (MvPolynomial.C c)) = algebraMap k A c := by
  let f : MatrixCoordinatePolynomial k n →ₐ[k] A :=
    MvPolynomial.aeval (Function.uncurry a)
  have hX (i j : Fin n) : f (MvPolynomial.X (i,j)) = a i j :=
    MvPolynomial.aeval_X _ _
  have hMatrix : f.mapMatrix (glUniversalMatrix k n) = a := by
    ext i j
    change f (MvPolynomial.X (i,j)) = a i j
    exact hX i j
  have hdet : IsUnit (f (glUniversalDet k n)) := by
    change IsUnit (f (glUniversalMatrix k n).det)
    rw [f.map_det, hMatrix]
    exact ha
  let F : GLCoordinate k n →+* A :=
    IsLocalization.Away.lift (glUniversalDet k n) (g := f.toRingHom) hdet
  have hF (p : MatrixCoordinatePolynomial k n) :
      F (algebraMap (MatrixCoordinatePolynomial k n) (GLCoordinate k n) p) = f p :=
    IsLocalization.Away.lift_eq (glUniversalDet k n) (g := f.toRingHom) hdet p
  have htop : f.range = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply Algebra.adjoin_le
    rintro x ⟨⟨i,j⟩, rfl⟩
    exact ⟨MvPolynomial.X (i,j), hX i j⟩
  refine ⟨F, ?_, fun i j => (hF _).trans (hX i j), ?_⟩
  · intro y
    obtain ⟨p, hp⟩ := (f.range_eq_top.mp htop) y
    exact ⟨algebraMap (MatrixCoordinatePolynomial k n) (GLCoordinate k n) p,
      (hF p).trans hp⟩
  · intro c
    rw [hF]
    exact MvPolynomial.aeval_C (f := Function.uncurry a) c

theorem exists_closedImmersion_glCoordinateSpec
    (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] :
    ∃ (n : ℕ) (F : GLCoordinate k n →+* A),
      IsClosedImmersion (Spec.map (CommRingCat.ofHom F)) ∧
      ∀ c : k, F (algebraMap (MatrixCoordinatePolynomial k n) (GLCoordinate k n)
        (MvPolynomial.C c)) = algebraMap k A c := by
  obtain ⟨n, a, hΔ, hε, hgen⟩ := exists_faithful_coalgebra_coefficientMatrix k A
  obtain ⟨F, hF, _, hbase⟩ := exists_surjective_glCoordinateHom a
    (coalgebraCoefficient_det_isUnit a hΔ hε) hgen
  exact ⟨n, F, IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom F) hF, hbase⟩

end
end DotTwoMerel

end Src_DotTwoGLCoordinateDraft

section Src_DotTwoHenselianEtaleTorsionDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra

namespace DotTwoMerel

theorem henselianEtale_residue_section_existsUnique
    {V : Type} [CommRing V] [HenselianLocalRing V]
    {Y : Scheme} (f : Y ⟶ Spec (CommRingCat.of V)) [Etale f]
    (y : Spec (CommRingCat.of (IsLocalRing.ResidueField V)) ⟶ Y)
    (hy : y ≫ f = Spec.map (CommRingCat.ofHom (IsLocalRing.residue V))) :
    ∃! s : Spec (CommRingCat.of V) ⟶ Y,
      s ≫ f = 𝟙 _ ∧ Spec.map (CommRingCat.ofHom (IsLocalRing.residue V)) ≫ s = y := by
  obtain ⟨s, hs, hr⟩ :=
    Smooth.exists_comp_eq_id_and_specMap_comp_eq_of_henselianLocalRing f y hy
  refine ⟨s, ⟨hs, hr⟩, ?_⟩
  intro z hz
  exact scheme_homs_eq_of_agree_on_residue f z s (hz.1.trans hs.symm) (hz.2.trans hr.symm)

theorem henselianRelativeTorsion_residue_existsUnique
    {R V : Type} [CommRing R] [CommRing V] [HenselianLocalRing V]
    {X : Scheme} {f : X ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (t : Spec (CommRingCat.of V) ⟶ Spec (CommRingCat.of R))
    (n : ℕ) [Etale (L.schemeNsmul n)] :
    let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue V))
    ∀ (y : SchemeHomOver (r ≫ t) f), L.IsTorsionPoint (r ≫ t) n y →
      ∃! x : SchemeHomOver t f, L.IsTorsionPoint t n x ∧ r ≫ x.1 = y.1 := by
  intro r y hy
  let m := L.schemeNsmul n
  let e := (L.one t).1
  have hm {T : Scheme} {b : T ⟶ Spec (CommRingCat.of R)} (w : SchemeHomOver b f) :
      (L.nsmul b n w).1 = w.1 ≫ m := by
    have h := L.nsmul_natural f b w.1 w.2 n RelativeGroupLaw.idPoint
    have hw : GoodReductionJacobian.schemeHomOverComp w.1 w.2
        (RelativeGroupLaw.idPoint (f := f)) = w := Subtype.ext (Category.comp_id _)
    rw [hw] at h
    exact (congrArg Subtype.val h).symm
  have hye : y.1 ≫ m = r ≫ e := by
    rw [← hm y, show L.nsmul (r ≫ t) n y = L.one (r ≫ t) from hy]
    exact (congrArg Subtype.val (L.one_natural t (r ≫ t) r rfl)).symm
  let π := pullback.snd m e
  let y₀ := pullback.lift y.1 r hye
  letI : Etale m := inferInstanceAs (Etale (L.schemeNsmul n))
  letI : Etale π := inferInstanceAs (Etale (pullback.snd m e))
  obtain ⟨s, ⟨hs, hsr⟩, _⟩ :=
    henselianEtale_residue_section_existsUnique π y₀ (pullback.lift_snd _ _ _)
  have hsm : (s ≫ pullback.fst m e) ≫ m = e := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]
  let x : SchemeHomOver t f := ⟨s ≫ pullback.fst m e, by
    calc
      (s ≫ pullback.fst m e) ≫ f = (s ≫ pullback.fst m e) ≫ m ≫ f := by
        rw [show m ≫ f = f from L.schemeNsmul_over n]
      _ = e ≫ f := by rw [← Category.assoc, hsm]
      _ = t := (L.one t).2⟩
  have hxT : L.IsTorsionPoint t n x := Subtype.ext ((hm x).trans hsm)
  have hxr : r ≫ x.1 = y.1 := by
    change r ≫ s ≫ pullback.fst m e = y.1
    rw [← Category.assoc, hsr]
    exact pullback.lift_fst _ _ _
  refine ⟨x, ⟨hxT, hxr⟩, ?_⟩
  intro z hz
  apply Subtype.ext
  apply scheme_homs_eq_of_agree_on_residue m z.1 x.1 _ (hz.2.trans hxr.symm)
  rw [← hm z, show L.nsmul t n z = L.one t from hz.1]
  exact hsm.symm

end DotTwoMerel

end Src_DotTwoHenselianEtaleTorsionDraft

section Src_DotTwoModelDimension

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open NeronModelInfra GoodReductionJacobian
namespace DotTwoMerel
universe u

theorem model_fibre_dimensions
    {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} [Smooth f]
    (G : RelativeGroupLaw R f) :
    ∃ d : ℕ, ∀ y : Spec (CommRingCat.of R), topologicalKrullDim (f.fiber y) = d := by
  obtain ⟨d, hd⟩ := G.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  let _ : SmoothOfRelativeDimension d f := hd
  refine ⟨d, fun y => ?_⟩
  have hy : (f.base ⁻¹' {y}).Nonempty := by
    refine ⟨(G.one (𝟙 _)).1 y, ?_⟩
    change (((G.one (𝟙 _)).1 ≫ f) y) = y
    rw [(G.one (𝟙 _)).2]
    rfl
  exact (IsHomeomorph.topologicalKrullDim_eq _ (f.fiberHomeo y).isHomeomorph).trans
    (SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq f d y hy)

theorem model_fibre_dimensions_eq
    {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} [Smooth f]
    (G : RelativeGroupLaw R f) (y z : Spec (CommRingCat.of R)) :
    topologicalKrullDim (f.fiber y) = topologicalKrullDim (f.fiber z) := by
  obtain ⟨d, hd⟩ := model_fibre_dimensions G
  exact (hd y).trans (hd z).symm

theorem model_field_baseChange_dimensions
    {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} [Smooth f]
    (G : RelativeGroupLaw R f) :
    ∃ d : ℕ, ∀ (k : Type u) [Field k]
      (j : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)),
      topologicalKrullDim ↥(pullback f j : Scheme.{u}) = d := by
  obtain ⟨d, hd⟩ := G.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  let _ : SmoothOfRelativeDimension d f := hd
  refine ⟨d, fun k _ j => ?_⟩
  let s : Spec (CommRingCat.of k) ⟶ pullback f j :=
    pullback.lift (G.one j).1 (𝟙 _) (by simpa using (G.one j).2)
  let _ : Nonempty ↥(pullback f j : Scheme.{u}) := ⟨s (IsLocalRing.closedPoint k)⟩
  let _ : SmoothOfRelativeDimension d (pullback.snd f j) := inferInstance
  exact le_antisymm
    (SmoothOfRelativeDimension.topologicalKrullDim_le (pullback.snd f j) d)
    (SmoothOfRelativeDimension.le_topologicalKrullDim (pullback.snd f j) d)
end DotTwoMerel

end Src_DotTwoModelDimension

section Src_DotTwoNativeNaturalGroup

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace DotTwoMerel
universe v u
section Native
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
variable (A : C) (J : ∀ T : C, AddCommGroup (T ⟶ A))
variable (hn : ∀ (T U : C) (a : T ⟶ U) (x y : U ⟶ A),
  a ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (a ≫ x) (a ≫ y))

def naturalCommGrpPresheaf : Cᵒᵖ ⥤ CommGrpCat.{v} where
  obj T := letI := J T.unop; CommGrpCat.of (Multiplicative (T.unop ⟶ A))
  map {T U} a := by
    letI := J T.unop
    letI := J U.unop
    exact CommGrpCat.ofHom ((naturalPrecompAddHom A J hn a.unop).toMultiplicative)
  map_id T := CommGrpCat.ext (fun x => Category.id_comp (Multiplicative.toAdd x))
  map_comp a b := CommGrpCat.ext (fun x => Category.assoc b.unop a.unop (Multiplicative.toAdd x))

def naturalCommGrpRepresentableBy :
    (naturalCommGrpPresheaf A J hn ⋙ forget CommGrpCat).RepresentableBy A where
  homEquiv := Multiplicative.ofAdd
  homEquiv_comp _ _ := rfl

abbrev nativeOfNaturalPointGroups : CommGrp C := by
  letI : CommGrpObj A := CommGrpObj.ofRepresentableBy A
    (naturalCommGrpPresheaf A J hn) (naturalCommGrpRepresentableBy A J hn)
  exact ⟨A⟩

theorem nativeOfNatural_mul (T : C) (x y : T ⟶ A) :
    letI : GrpObj A := (nativeOfNaturalPointGroups A J hn).grp
    x * y = @Add.add _ (J T).toAdd x y := by
  exact ((yonedaGrpObjIsoOfRepresentableBy A
    (naturalCommGrpPresheaf A J hn ⋙ forget₂ CommGrpCat GrpCat)
    (naturalCommGrpRepresentableBy A J hn)).hom.app (Opposite.op T)).hom.map_mul x y

theorem nativeOfNatural_one (T : C) :
    letI : GrpObj A := (nativeOfNaturalPointGroups A J hn).grp
    (1 : T ⟶ A) = @Zero.zero _ (J T).toZero := by
  exact ((yonedaGrpObjIsoOfRepresentableBy A
    (naturalCommGrpPresheaf A J hn ⋙ forget₂ CommGrpCat GrpCat)
    (naturalCommGrpRepresentableBy A J hn)).hom.app (Opposite.op T)).hom.map_one

def nativeHomOfPointAdd (f : A ⟶ A)
    (h : ∀ (T : C) (x y : T ⟶ A),
      @Add.add _ (J T).toAdd x y ≫ f = @Add.add _ (J T).toAdd (x ≫ f) (y ≫ f)) :
    nativeOfNaturalPointGroups A J hn ⟶ nativeOfNaturalPointGroups A J hn := by
  let G := nativeOfNaturalPointGroups A J hn
  letI : GrpObj A := G.grp
  have hop (T : C) (x y : T ⟶ A) : (x * y) ≫ f = (x ≫ f) * (y ≫ f) := by
    simp only [nativeOfNatural_mul A J hn]
    exact h T x y
  have hzero (T : C) : (1 : T ⟶ A) ≫ f = 1 := by
    letI := J T
    let m : (T ⟶ A) →+ (T ⟶ A) := AddMonoidHom.mk' (fun x => x ≫ f) (h T)
    simp only [nativeOfNatural_one A J hn]
    exact m.map_zero
  letI : IsMonHom f := by
    constructor
    · rw [MonObj.one_eq_one]
      exact hzero (𝟙_ C)
    · calc
        μ[A] ≫ f = (fst A A * snd A A) ≫ f := by rw [MonObj.mul_eq_mul]
        _ = (fst A A ≫ f) * (snd A A ≫ f) := hop _ _ _
        _ = (f ⊗ₘ f) ≫ μ[A] := by
          rw [MonObj.mul_eq_mul, MonObj.comp_mul, tensorHom_fst, tensorHom_snd]
  exact InducedCategory.homMk (Grp.homMk (A := G.toGrp) (B := G.toGrp) f)

end Native
end DotTwoMerel

end Src_DotTwoNativeNaturalGroup

section Src_DotTwoNativeTateUnipotenceDraft

namespace DotTwoMerel

theorem nativeTateAction_sub_one_nilpotent_of_conj_pow
    (l : ℕ) [Fact l.Prime] (hl3 : 3 ≤ l)
    {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ_[l] (TateModule l A)) (F s : G)
    (h1 : ∀ x : A, l • x = 0 → s • x = x) (q : ℕ) (hq : 1 < q)
    (hc : ∀ n : ℕ, ∀ x : A, l ^ n • x = 0 → (F * s * F⁻¹) • x = s ^ q • x) :
    IsNilpotent (nativeTateAction l G A s - 1) := by
  let B := LinearMap.toMatrixAlgEquiv b
  let ρ : G →* Matrix ι ι ℤ_[l] := B.toRingHom.toMonoidHom.comp (nativeTateAction l G A)
  let M := ρ s
  obtain ⟨N, hN⟩ := nativeTateMatrix_one_add_prime_smul l b s h1
  have hMN : M = 1 + (l : ℤ_[l]) • N := hN
  have heq : ρ (F * s * F⁻¹) = M ^ q := by
    change B (nativeTateAction l G A (F * s * F⁻¹)) = (B (nativeTateAction l G A s)) ^ q
    rw [nativeTateAction_conj_eq_pow l F s q hc, map_pow]
  have hχ : (M ^ q).charpoly = M.charpoly := by
    calc
      (M ^ q).charpoly = (ρ (F * s * F⁻¹)).charpoly := congrArg Matrix.charpoly heq.symm
      _ = M.charpoly := by
        rw [ρ.map_mul, ρ.map_mul, Matrix.charpoly_mul_comm, ← mul_assoc,
          ← ρ.map_mul F⁻¹ F, inv_mul_cancel, map_one, one_mul] <;> rfl
  let a : ℤ_[l] →+* ℚ_[l] := algebraMap ℤ_[l] ℚ_[l]
  have hχ' : ((M.map a) ^ q).charpoly = (M.map a).charpoly := by
    simpa only [← Matrix.charpoly_map, Matrix.map_pow] using congrArg (Polynomial.map a) hχ
  obtain ⟨n, hn⟩ := padicOddLevelMatrixUnipotent_of_charpoly_pow l hl3 M N hMN q hq hχ'
  refine ⟨n, B.injective ?_⟩
  change B ((nativeTateAction l G A s - 1) ^ n) = B 0
  rw [map_pow, map_sub, map_one, map_zero]
  exact hn

end DotTwoMerel

end Src_DotTwoNativeTateUnipotenceDraft

section Src_DotTwoNeronPort033

section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace NeronModelInfra

structure IsIndexOneExtension (R R' : Type u) [CommRing R] [IsLocalRing R]
    [CommRing R'] [IsLocalRing R'] [Algebra R R'] [IsLocalHom (algebraMap R R')] : Prop where

  map_maximalIdeal :
    Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R'

  formallySmooth_residueField :
    Algebra.FormallySmooth (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R')

theorem IsIndexOneExtension.refl (R : Type u) [CommRing R] [IsLocalRing R] :
    IsIndexOneExtension R R where
  map_maximalIdeal := by
    rw [Algebra.algebraMap_self, Ideal.map_id]
  formallySmooth_residueField := by
    have e : (IsLocalRing.ResidueField.instAlgebra :
        Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R)) =
        Algebra.id (IsLocalRing.ResidueField R) := by
      apply Algebra.algebra_ext
      intro x
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
      rfl
    have h : @Algebra.FormallySmooth (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R)
        _ _ (Algebra.id (IsLocalRing.ResidueField R)) := inferInstance
    rw [e]
    exact h

section PointGenericFibre

variable {R : Type u} [CommRing R] {K : Type u} [Field K] [Algebra R K]
variable {R' : Type u} [CommRing R'] [Algebra R R']
variable {K' : Type u} [CommRing K'] [Algebra R' K'] [Algebra R K']
  [IsScalarTower R R' K'] [Algebra K K'] [IsScalarTower R K K']

theorem specMap_algebraMap_comp_specMap_algebraMap
    (R K R' K' : Type u) [CommRing R] [Field K] [Algebra R K]
    [CommRing R'] [Algebra R R'] [CommRing K'] [Algebra R' K'] [Algebra R K']
    [IsScalarTower R R' K'] [Algebra K K'] [IsScalarTower R K K'] :
    Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R R')) =
      Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]

variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}

def pointGenericFibre
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f) :
    SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K K')))
      (pullback.snd f (specGenericFibreInclusion R K)) :=
  ⟨pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫ x.1)
      (Spec.map (CommRingCat.ofHom (algebraMap K K')))
      (by rw [Category.assoc, x.2, specGenericFibreInclusion_eq,
        specMap_algebraMap_comp_specMap_algebraMap R K R' K']),
    pullback.lift_snd _ _ _⟩

@[simp]
theorem pointGenericFibre_coe_comp_fst
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f) :
    (pointGenericFibre (K := K) (K' := K') x).1 ≫
        pullback.fst f (specGenericFibreInclusion R K) =
      Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫ x.1 :=
  pullback.lift_fst _ _ _

@[simp]
theorem pointGenericFibre_coe_comp_snd
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f) :
    (pointGenericFibre (K := K) (K' := K') x).1 ≫
        pullback.snd f (specGenericFibreInclusion R K) =
      Spec.map (CommRingCat.ofHom (algebraMap K K')) :=
  pullback.lift_snd _ _ _

end PointGenericFibre

structure ModelFamily (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    {AK : Scheme.{u}} (gK : AK ⟶ Spec (CommRingCat.of K)) where

  ι : Type u

  X : ι → Scheme.{u}

  str : ∀ i, X i ⟶ Spec (CommRingCat.of R)

  chart : ∀ i, SchemeHomOver (pullback.snd (str i) (specGenericFibreInclusion R K)) gK

  isOpenImmersion_chart : ∀ i, IsOpenImmersion (chart i).1

instance ModelFamily.s4inst0 {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {AK : Scheme.{u}} {gK : AK ⟶ Spec (CommRingCat.of K)} (T : ModelFamily R K gK) (i : T.ι) :
    IsOpenImmersion (T.chart i).1 := T.isOpenImmersion_chart i

def ModelFamily.CatchesIndexOnePoints
    {R K : Type u} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K]
    {AK : Scheme.{u}} {gK : AK ⟶ Spec (CommRingCat.of K)} (M : ModelFamily R K gK) : Prop :=
  ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
    [IsLocalHom (algebraMap R R')]
    (K' : Type u) [Field K'] [Algebra R' K'] [IsFractionRing R' K']
    [Algebra R K'] [IsScalarTower R R' K'] [Algebra K K'] [IsScalarTower R K K'],
    IsIndexOneExtension R R' →
    ∀ a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K K'))) gK,
      ∃ (i : M.ι) (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (M.str i)),
        schemeHomOverComp (pointGenericFibre x) (M.chart i) = a

end NeronModelInfra

end
end

end Src_DotTwoNeronPort033

section Src_DotTwoNeronPort046

section SmoothStalkNormality

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs.Smooth_isDomain_and_isIntegrallyClosed_stalk

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

end Smooth_isDomain_and_isIntegrallyClosed_stalk
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.Smooth_isDomain_and_isIntegrallyClosed_stalk
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
theorem AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk
    {U S : Scheme.{u}} (f : U ⟶ S) [Smooth f]
    [IsAffine S] [IsDomain Γ(S, ⊤)] [IsIntegrallyClosed Γ(S, ⊤)] (y : U) :
    IsDomain (U.presheaf.stalk y) ∧ IsIntegrallyClosed (U.presheaf.stalk y) := by
  obtain ⟨W, hW, hyW, -⟩ := exists_isAffineOpen_mem_and_subset (X := U) (x := y) (U := ⊤) trivial
  have hle : W ≤ f ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial
  let _ : Algebra Γ(S, ⊤) Γ(U, W) := (f.appLE ⊤ W hle).hom.toAlgebra
  let _ : Algebra.Smooth Γ(S, ⊤) Γ(U, W) := Smooth.smooth_appLE f (isAffineOpen_top S) hW hle
  let _ : Algebra Γ(U, W) (U.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk U.presheaf (⟨y, hyW⟩ : W)
  let _ : IsLocalization.AtPrime (U.presheaf.stalk y) (hW.primeIdealOf ⟨y, hyW⟩).asIdeal :=
    hW.isLocalization_stalk ⟨y, hyW⟩
  exact (open Algebra.Smooth in
    isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
      Γ(S, ⊤) Γ(U, W)
      (hW.primeIdealOf ⟨y, hyW⟩).asIdeal (U.presheaf.stalk y))
theorem AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk_of_field
    {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [Smooth f] (x : X) :
    IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) := by
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv
  let : IsDomain Γ(Spec (CommRingCat.of k), ⊤) := MulEquiv.isDomain k e.toMulEquiv
  let : IsIntegrallyClosed Γ(Spec (CommRingCat.of k), ⊤) := IsIntegrallyClosed.of_equiv e.symm
  exact Smooth.isDomain_and_isIntegrallyClosed_stalk f x
end
end ProofImplementation

end SmoothStalkNormality

section Smooth_isRegularLocalRing_stalk

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs.Smooth_isRegularLocalRing_stalk

universe u
open CategoryTheory AlgebraicGeometry IsLocalRing

end Smooth_isRegularLocalRing_stalk
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.Smooth_isRegularLocalRing_stalk
universe u
open CategoryTheory AlgebraicGeometry IsLocalRing
theorem AlgebraicGeometry.Smooth.isRegularLocalRing_stalk
    {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    [Smooth f] (x : X) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  classical
  obtain ⟨U, hU, V, hV, hxV, hle, hstd⟩ :=
    Smooth.exists_isStandardSmooth (f := f) x
  have hfxU : f.base x ∈ U := hle hxV
  obtain rfl : U = ⊤ := top_le_iff.mp fun y _ => by
    rw [Subsingleton.elim y (f.base x)]; exact hfxU
  let e : k ≃+* Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
  let ψ : k →+* Γ(X, V) := (f.appLE ⊤ V hle).hom.comp e.toRingHom
  have hψ : ψ.IsStandardSmooth :=
    RingHom.isStandardSmooth_respectsIso.2 _ e hstd
  let : Algebra k Γ(X, V) := ψ.toAlgebra
  have : Algebra.IsStandardSmooth k Γ(X, V) :=
    (RingHom.isStandardSmooth_algebraMap).mp hψ
  have hreg : IsRegularLocalRing (Localization.AtPrime (hV.primeIdealOf ⟨x, hxV⟩).asIdeal) :=
    isRegularLocalRing_localization_atPrime_of_isStandardSmooth k Γ(X, V)
      (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  let : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ V x hxV).hom.toAlgebra
  have := hV.isLocalization_stalk ⟨x, hxV⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl
      (Localization.AtPrime (hV.primeIdealOf ⟨x, hxV⟩).asIdeal) (X.presheaf.stalk x)).toRingEquiv
end
end ProofImplementation

end Smooth_isRegularLocalRing_stalk

end Src_DotTwoNeronPort046

section Src_DotTwoNeronPort074

open AlgebraicCurves.Foundations.Algebra.Proofs.Module_depth_quotSMulTop_succ_eq

theorem Module.depth_le_ringKrullDim_quotient_of_mem_associatedPrimes
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    {p : Ideal R} (hp : p ∈ associatedPrimes R M) :
    (Module.depth R M : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) :=
  Ws14Port.Module.depth_le_ringKrullDim_quotient_of_mem_associatedPrimes M hp

end Src_DotTwoNeronPort074

section Src_DotTwoNeronPort075

open AlgebraicCurves.Foundations.Algebra.Proofs.Module_depth_quotSMulTop_succ_eq

theorem Module.depth_quotient_eq_depth
    {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R) [IsLocalRing (R ⧸ I)]
    (N : Type*) [AddCommGroup N] [Module R N] [Module (R ⧸ I) N] [IsScalarTower R (R ⧸ I) N] :
    Module.depth (R ⧸ I) N = Module.depth R N :=
  Ws14Port.Module.depth_quotient_eq_depth I N

end Src_DotTwoNeronPort075

section Src_DotTwoNeronPort077

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace Ideal_height_map_quotientMk_span_singleton_add_one

universe u

open IsLocalRing

end Ideal_height_map_quotientMk_span_singleton_add_one
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Ideal_height_map_quotientMk_span_singleton_add_one
universe u
open IsLocalRing
theorem Ideal.height_map_quotientMk_span_singleton_add_one
    {R : Type u} [CommRing R] [IsNoetherianRing R] (p : Ideal R) [p.IsPrime] {x : R} (hx : x ∈ p)
    (hxmin : ∀ q ∈ minimalPrimes R, q ≤ p → x ∉ q) :
    (p.map (Ideal.Quotient.mk (Ideal.span {x}))).height + 1 = p.height := by
  classical
  set J : Ideal R := Ideal.span {x} with hJ
  set P : Ideal (R ⧸ J) := p.map (Ideal.Quotient.mk J) with hP
  have hJp : J ≤ p := by rw [hJ, Ideal.span_singleton_le_iff_mem]; exact hx
  have hker : RingHom.ker (Ideal.Quotient.mk J) ≤ p := by rw [Ideal.mk_ker]; exact hJp
  have hPprime : P.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hcomap : P.comap (Ideal.Quotient.mk J) = p := by
    rw [hP, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.mpr hJp]
  have : P.LiesOver p := ⟨by rw [Ideal.under_def, Ideal.Quotient.algebraMap_eq, hcomap]⟩
  let Rp := Localization.AtPrime p
  have hxm : algebraMap R Rp x ∈ maximalIdeal Rp :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff Rp p x).mpr hx
  have hxmin' : ∀ Q ∈ minimalPrimes Rp, algebraMap R Rp x ∉ Q := by
    intro Q hQ hxQ
    have hQp : Q.IsPrime := hQ.1.1
    let q : Ideal R := Q.comap (algebraMap R Rp)
    have hqp : q ≤ p := by
      have : Q ≤ maximalIdeal Rp := IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top hQp)
      simpa [q, IsLocalization.AtPrime.under_maximalIdeal Rp p] using Ideal.comap_mono (f :=
        algebraMap R Rp) this
    have hqmin : q ∈ minimalPrimes R := by
      rw [minimalPrimes_eq_minimals]
      refine ⟨Ideal.comap_isPrime _ Q, fun q' hq' hq'q => ?_⟩
      have : q'.IsPrime := hq'
      have hdisj : Disjoint (p.primeCompl : Set R) q' := by
        rw [Set.disjoint_left]
        intro r hr hr'
        exact hr (hqp (hq'q hr'))
      have hQ'p : (q'.map (algebraMap R Rp)).IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl Rp q' hq' hdisj
      have hle : q'.map (algebraMap R Rp) ≤ Q := by
        calc q'.map (algebraMap R Rp) ≤ q.map (algebraMap R Rp) := Ideal.map_mono hq'q
          _ = Q := IsLocalization.map_under p.primeCompl Rp Q
      have hge : Q ≤ q'.map (algebraMap R Rp) := hQ.2 ⟨hQ'p, bot_le⟩ hle
      intro r hr
      have : algebraMap R Rp r ∈ q'.map (algebraMap R Rp) := hge hr
      have h' : r ∈ Ideal.under R (q'.map (algebraMap R Rp)) := this
      rwa [IsLocalization.under_map_of_isPrime_disjoint p.primeCompl Rp hq' hdisj] at h'
    exact hxmin q hqmin hqp hxQ
  have hdim :=
    IsLocalRing.ringKrullDim_quotient_span_singleton_add_one_of_forall_minimalPrimes_notMem hxm
    hxmin'
  have h1 : ringKrullDim Rp = p.height := IsLocalization.AtPrime.ringKrullDim_eq_height p Rp
  have hmapJ : J.map (algebraMap R Rp) = Ideal.span {algebraMap R Rp x} := by
    rw [hJ, Ideal.map_span, Set.image_singleton]
  have hsub : Algebra.algebraMapSubmonoid (R ⧸ J) p.primeCompl = P.primeCompl :=
    Ideal.algebraMapSubmonoid_primeCompl_of_liesOver_surjective P p Ideal.Quotient.mk_surjective
  have : IsLocalization.AtPrime (Rp ⧸ J.map (algebraMap R Rp)) P := by
    rw [IsLocalization.AtPrime, ← hsub]
    infer_instance
  have h2 : ringKrullDim (Rp ⧸ J.map (algebraMap R Rp)) = P.height :=
    IsLocalization.AtPrime.ringKrullDim_eq_height P (Rp ⧸ J.map (algebraMap R Rp))
  rw [hmapJ] at h2
  rw [h2, h1] at hdim
  exact_mod_cast hdim
end
end ProofImplementation

end Src_DotTwoNeronPort077

section Src_DotTwoNeronPort140

noncomputable section

open CategoryTheory CategoryTheory.Limits
open SchemeTheory.Descent.QuotientGluing.AlgebraicGeometry.Scheme.QuotGlue

namespace AlgebraicGeometry.Scheme

universe u

theorem exists_quotient_of_forall_exists_quotient_restrict
    {X R : Scheme.{u}} (s t : R ⟶ X)
    (W : X → X.Opens) (hxW : ∀ x, x ∈ W x) (hinv : ∀ x, s ⁻¹ᵁ W x = t ⁻¹ᵁ W x)
    (loc : ∀ x, ∃ (Y : Scheme.{u}) (p : (W x).toScheme ⟶ Y),
      (s ∣_ W x) ≫ p = ((R.isoOfEq (hinv x)).hom ≫ (t ∣_ W x)) ≫ p ∧
      IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
      IsPullback (s ∣_ W x) ((R.isoOfEq (hinv x)).hom ≫ (t ∣_ W x)) p p) :
    ∃ (Y : Scheme.{u}) (p : X ⟶ Y) (w : s ≫ p = t ≫ p),
      IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
      IsPullback s t p p ∧ Nonempty (IsColimit (Cofork.ofπ p w)) := by
  let qdata (x : X) : ∃ (Y : Scheme.{u}) (p : (W x).toScheme ⟶ Y),
      (s ∣_ W x) ≫ p = ((R.isoOfEq (hinv x)).hom ≫ (t ∣_ W x)) ≫ p ∧
      QuasiCompact p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
      IsPullback (s ∣_ W x) ((R.isoOfEq (hinv x)).hom ≫ (t ∣_ W x)) p p := by
    obtain ⟨Y, p, h, hf, hflat, hl, hs, hpb⟩ := loc x
    let : IsFinite p := hf
    exact ⟨Y, p, h, inferInstance, hflat, hl, hs, hpb⟩
  have hfinite (x : X) : IsFinite (ploc s t W hinv qdata x) := by
    obtain ⟨Y, p, hw₀, hfin, hflat, hlfp, hsurj, hpb₀⟩ := loc x
    let : IsFinite p := hfin
    let : Flat p := hflat
    let : LocallyOfFinitePresentation p := hlfp
    let : Surjective p := hsurj
    let q := ploc s t W hinv qdata x
    have hq := ploc_spec s t W hinv qdata x
    let : QuasiCompact q := hq.2.1
    let : Flat q := hq.2.2.1
    let : LocallyOfFinitePresentation q := hq.2.2.2.1
    let : Surjective q := hq.2.2.2.2.1
    let k₀ : IsKernelPair p (s ∣_ W x) (tW s t W hinv x) := hpb₀
    let k₁ : IsKernelPair q (s ∣_ W x) (tW s t W hinv x) := hq.2.2.2.2.2
    let c₀ : IsColimit (Cofork.ofπ p hw₀) := k₀.toCoequalizer (regularEpiOfEffectiveEpi p)
    let c₁ : IsColimit (Cofork.ofπ q hq.1) := k₁.toCoequalizer (regularEpiOfEffectiveEpi q)
    let e := c₀.coconePointUniqueUpToIso c₁
    have he : p ≫ e.hom = q :=
      IsColimit.comp_coconePointUniqueUpToIso_hom c₀ c₁ WalkingParallelPair.one
    change IsFinite q
    rw [← he]
    infer_instance
  have hAffine : HasAffineProperty (@IsFinite : MorphismProperty Scheme.{u})
      (affineAnd RingHom.Finite) :=
    (HasAffineProperty.affineAnd_iff (@IsFinite : MorphismProperty Scheme.{u})
      RingHom.finite_respectsIso RingHom.finite_localizationPreserves.away
      RingHom.finite_ofLocalizationSpan).mpr (fun {_ _} f => isFinite_iff f)
  let : IsZariskiLocalAtTarget (@IsFinite : MorphismProperty Scheme.{u}) :=
    (HasAffineProperty.iff.mp hAffine).1
  let p := pglued hxW qdata
  have hfin : IsFinite p := property_pglued hxW qdata (@IsFinite.{u}) hfinite
  let : Flat p := flat_pglued hxW qdata
  let : LocallyOfFinitePresentation p := lfp_pglued hxW qdata
  let : Surjective p := surjective_pglued hxW qdata
  have hk : IsKernelPair p s t := isPullback_pglued hxW qdata
  exact ⟨_, p, s_pglued hxW qdata, hfin, inferInstance, inferInstance, inferInstance,
    hk, ⟨hk.toCoequalizer (regularEpiOfEffectiveEpi p)⟩⟩

end AlgebraicGeometry.Scheme

end

end Src_DotTwoNeronPort140

section Src_DotTwoNeronPort174

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_isInvertible_det_of_isLocallyFreeOfRank

universe u

open CategoryTheory AlgebraicGeometry

end Scheme_Modules_isInvertible_det_of_isLocallyFreeOfRank
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end ProofImplementation
section
open AlgebraicCurves
open AlgebraicCurves.Geometry
open AlgebraicCurves.Geometry.Sheaves
open AlgebraicCurves.Geometry.Sheaves.Proofs
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_isInvertible_det_of_isLocallyFreeOfRank
universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.isInvertible_det_of_isLocallyFreeOfRank {X :
  Scheme.{u}} {n : ℕ} {M : X.Modules}
    (hM : Scheme.Modules.IsLocallyFreeOfRank n M) :
    Scheme.Modules.IsInvertible (Scheme.Modules.det n M) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hxU, ⟨e⟩⟩ := hM.exists_trivialization x
  obtain ⟨e₁⟩ :=
      AlgebraicGeometry.Scheme.Modules.nonempty_pullback_exteriorPower_iso_exteriorPower_pullback n
      U M
  obtain ⟨e₂⟩ := AlgebraicGeometry.Scheme.Modules.nonempty_exteriorPower_free_iso_unit (U :
      Scheme.{u}) n
  exact ⟨U, hxU, ⟨e₁ ≪≫ (Scheme.Modules.exteriorPower (U : Scheme.{u}) n).mapIso e ≪≫ e₂⟩⟩
end

end Src_DotTwoNeronPort174

section Src_DotTwoNeronPort244

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_d_sq
open ProjSpaceCech

universe u

noncomputable section

open Finset Function MvPolynomial

namespace ProjSpaceCech

section GradAltdSq

variable {R : Type u} [CommRing R] {n : ℕ}
variable (D : GradedModule R n)

namespace GradedModule
open GradedModule
end GradedModule
open scoped GradedModule in
theorem GradedModule.d_sq' (i : ℕ) :
    GradedModule.d D (i + 1) ∘ₗ GradedModule.d D i = 0 := by
  refine LinearMap.ext fun f => funext fun s => ?_
  rw [LinearMap.comp_apply, GradedModule.d_apply, LinearMap.zero_apply, Pi.zero_apply]
  simp only [GradedModule.d_apply, map_sum, map_smul, Finset.smul_sum, smul_smul,
    ← pow_add]
  simp only [GradedModule.faceRes]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  set S : Finset (Fin (i + 3) × Fin (i + 2)) := {ab | (ab.1 : ℕ) ≤ (ab.2 : ℕ)}
  rw [← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij
    (fun ab (hab : ab ∈ S) =>
      (ab.2.succ, Fin.castLT ab.1
        (Nat.lt_of_le_of_lt (Finset.mem_filter.mp hab).2 ab.2.isLt)))
    ?hmem ?hinj ?hsurj ?hterm
  case hmem =>
    rintro ⟨a, b⟩ hab
    simp only [S, Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_succ, not_le, Fin.val_castLT]
    exact Nat.lt_succ_of_le (Finset.mem_filter.mp hab).2
  case hinj =>
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    exact Prod.ext (Fin.eq_of_val_eq (by simpa using congrArg Fin.val h2))
      (Fin.succ_injective _ h1)
  case hsurj =>
    rintro ⟨a', b'⟩ hab'
    have hlt : (b' : ℕ) < (a' : ℕ) := by
      simpa [S, Finset.compl_filter, Finset.mem_filter, not_le] using hab'
    have ha'0 : a' ≠ 0 := by
      intro h
      have hlt0 : (b' : ℕ) < 0 := by simpa only [h, Fin.val_zero] using hlt
      exact (Nat.not_lt_zero _) hlt0
    refine ⟨(Fin.castSucc b', a'.pred ha'0), ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
        Fin.val_pred]; omega
    · exact Prod.ext (Fin.succ_pred a' ha'0)
        (Fin.eq_of_val_eq (by simp only [Fin.val_castLT, Fin.val_castSucc]))
  case hterm =>
    rintro ⟨a, b⟩ hab
    have hba : (a : ℕ) ≤ (b : ℕ) := (Finset.mem_filter.mp hab).2
    set a' : Fin (i + 2) := Fin.castLT a (Nat.lt_of_le_of_lt hba b.isLt)
    have halt : a' ≤ b := Fin.le_def.mpr (by simpa [a'] using hba)
    have hacs : a'.castSucc = a := Fin.eq_of_val_eq rfl
    have hface :
        Idx.face n (Idx.face n s a) b
          = Idx.face n (Idx.face n s b.succ) a' := by
      apply Subtype.ext
      change s.1 ∘ (Fin.succAbove a ∘ Fin.succAbove b)
        = s.1 ∘ (Fin.succAbove b.succ ∘ Fin.succAbove a')
      rw [← hacs, Fin.succAbove_comp_succAbove_of_le halt]
    have hsign : ((-1 : R) ^ ((a : ℕ) + (b : ℕ)))
        = -((-1 : R) ^ (((b.succ : Fin (i + 3)) : ℕ) + (a' : ℕ))) := by
      simp only [Fin.val_succ, a', Fin.val_castLT]
      rw [show ((b : ℕ) + 1 + (a : ℕ)) = ((a : ℕ) + (b : ℕ)) + 1 from by ring, pow_succ]
      ring
    simp only [Fin.val_succ, a', Fin.val_castLT] at hsign ⊢
    rw [hsign, neg_smul]
    refine congrArg Neg.neg (congrArg₂ (· • ·) rfl ?_)
    have key : ∀ {t t' : Idx n i} (heq : t = t')
        {K K'} (h1 : Idx.img n t ⊆ K) (h1' : K ⊆ Idx.img n s)
        (h2 : Idx.img n t' ⊆ K') (h2' : K' ⊆ Idx.img n s),
        (GradedModule.secIncl D h1') ((GradedModule.secIncl D h1) (f t))
          = (GradedModule.secIncl D h2') ((GradedModule.secIncl D h2) (f t')) := by
      rintro t _ rfl K K' h1 h1' h2 h2'
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
        GradedModule.secIncl_trans, GradedModule.secIncl_trans]
    exact key hface (Idx.img_face_subset n _ b)
      (Idx.img_face_subset n s a)
      (Idx.img_face_subset n _ a')
      (Idx.img_face_subset n s b.succ)

open scoped GradedModule in
theorem GradedModule.range_d_le_ker (i : ℕ) :
    LinearMap.range (GradedModule.d D i)
      ≤ LinearMap.ker (GradedModule.d D (i + 1)) := by
  rintro _ ⟨f, rfl⟩
  exact LinearMap.congr_fun (GradedModule.d_sq' D i) f

end GradAltdSq

end ProjSpaceCech

end
end ProjSpaceCech_GradedModule_d_sq
end Proofs
end Cech
end Cohomology
end AlgebraicCurves
noncomputable section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Cech AlgebraicCurves.Cohomology.Cech.Proofs AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_d_sq
universe u
open Finset Function MvPolynomial
theorem ProjSpaceCech.GradedModule.d_sq {R : Type u} [CommRing R] {n : ℕ} (D :
    ProjSpaceCech.GradedModule R n) (i : ℕ) :
    ProjSpaceCech.GradedModule.d D (i + 1) ∘ₗ ProjSpaceCech.GradedModule.d D i = 0 :=
  ProjSpaceCech.GradedModule.d_sq' D i
end
end ProofImplementation

end Src_DotTwoNeronPort244

section Src_DotTwoNilpotentQuotientDetCloseDraft

namespace DotTwoMerel

theorem nilpotent_eq_zero_of_integral_quotient_inverse_det
    {E V : Type*} [Field E] [CharZero E] [AddCommGroup V] [Module E V] [Module.Finite E V]
    (q g d : ℕ) (hq1 : 1 < q) (U : Module.End E V) (F : V ≃ₗ[E] V)
    (hF : U.ker ≤ U.ker.comap F.toLinearMap)
    (hH : U.ker ≤ U.ker.comap F.symm.toLinearMap)
    (hDetF : F.toLinearMap.det = (q : E) ^ g)
    (hDetK : (F.toLinearMap.restrict hF).det = (q : E) ^ d)
    (hDimV : Module.finrank E V = 2 * g)
    (hDimK : Module.finrank E U.ker = 2 * d)
    (hInt : IsIntegral ℤ (U.ker.mapQ U.ker F.symm.toLinearMap hH).det) : U = 0 := by
  let K := U.ker
  let A : Module.End E (V ⧸ K) := K.mapQ K F.symm.toLinearMap hH
  let B : Module.End E (V ⧸ K) := K.mapQ K F.toLinearMap hF
  have hComp : B.comp A = LinearMap.id := by
    apply K.quot_hom_ext
    intro x
    change K.mkQ (F (F.symm x)) = K.mkQ x
    rw [F.apply_symm_apply]
  have hDetComp : B.det * A.det = 1 := by
    rw [← LinearMap.det_comp, hComp, LinearMap.det_id]
  have hFactor : (q : E) ^ g = (q : E) ^ d * B.det := by
    calc
      _ = F.toLinearMap.det := hDetF.symm
      _ = (F.toLinearMap.restrict hF).det * B.det := LinearMap.det_eq_det_mul_det K _ hF
      _ = _ := by rw [hDetK]
  have hq : (q : E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hA : A.det = (q : E) ^ d / (q : E) ^ g := by
    apply (eq_div_iff (pow_ne_zero _ hq)).2
    calc
      _ = A.det * ((q : E) ^ d * B.det) := congrArg (fun z => A.det * z) hFactor
      _ = (q : E) ^ d * (B.det * A.det) := by ac_rfl
      _ = _ := by rw [hDetComp, mul_one]
  have hAR : A.det = (((q : ℚ) ^ d / (q : ℚ) ^ g : ℚ) : E) := by
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast] using hA
  change IsIntegral ℤ A.det at hInt
  have hIR : IsIntegral ℤ ((q : ℚ) ^ d / (q : ℚ) ^ g) := by
    apply (isIntegral_ratCast_iff (K := E)).mp
    rw [← hAR]
    exact hInt
  have hgd : g ≤ d := by
    by_contra hn
    have hlt : d < g := lt_of_not_ge hn
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hIR
    change (m : ℚ) = (q : ℚ) ^ d / (q : ℚ) ^ g at hm
    have hqQ : 1 < (q : ℚ) := by exact_mod_cast hq1
    have hqP : 0 < (q : ℚ) := zero_lt_one.trans hqQ
    have hm0 : 0 < (m : ℚ) := by rw [hm]; exact div_pos (pow_pos hqP _) (pow_pos hqP _)
    have hm1 : (m : ℚ) < 1 := by
      rw [hm]
      exact (div_lt_one (pow_pos hqP _)).2 (pow_lt_pow_right₀ hqQ hlt)
    have hm0' : 0 < m := by exact_mod_cast hm0
    have hm1' : m < 1 := by exact_mod_cast hm1
    omega
  have hdg : d ≤ g := by
    have h := Submodule.finrank_le U.ker
    rw [hDimK, hDimV] at h
    omega
  exact LinearMap.ker_eq_top.mp (Submodule.eq_top_of_finrank_eq
    (hDimK.trans ((congrArg (fun n : ℕ => 2 * n) (le_antisymm hdg hgd)).trans hDimV.symm)))

theorem symm_stabilizes_of_finite_stable
    {E V : Type*} [Field E] [AddCommGroup V] [Module E V] [Module.Finite E V]
    (K : Submodule E V) (F : V ≃ₗ[E] V) (hF : K ≤ K.comap F.toLinearMap) :
    K ≤ K.comap F.symm.toLinearMap := by
  let a := F.toLinearMap.restrict hF
  have ha : Function.Injective a := by
    intro x y hxy
    exact Subtype.ext (F.injective (congrArg (fun z : K => (z : V)) hxy))
  have hs : Function.Surjective a := LinearMap.surjective_of_injective ha
  intro x hx
  obtain ⟨y, hy⟩ := hs ⟨x, hx⟩
  have hxy : F (y : V) = x := congrArg (fun z : K => (z : V)) hy
  change F.symm x ∈ K
  rw [← hxy, F.symm_apply_apply]
  exact y.property

theorem unipotent_eq_zero_of_reciprocal_kernel_eigenvalues
    {E V : Type*} [Field E] [IsAlgClosed E] [CharZero E]
    [AddCommGroup V] [Module E V] [Module.Finite E V]
    (q g d : ℕ) (hq1 : 1 < q) (U : Module.End E V) (F : V ≃ₗ[E] V)
    (hU : IsNilpotent U) (hF : U.ker ≤ U.ker.comap F.toLinearMap)
    (hConj : F.toLinearMap * U * F.symm.toLinearMap = (1 + U) ^ q - 1)
    (hDetF : F.toLinearMap.det = (q : E) ^ g)
    (hDetK : (F.toLinearMap.restrict hF).det = (q : E) ^ d)
    (hDimV : Module.finrank E V = 2 * g)
    (hDimK : Module.finrank E U.ker = 2 * d)
    (hKer : ∀ a : E, a ≠ 0 → Module.End.HasEigenvalue
      (F.toLinearMap.restrict (p := U.ker) (q := U.ker) (fun _ hx => hF hx)) a →
      IsIntegral ℤ ((q : E) / a)) : U = 0 := by
  have hH := symm_stabilizes_of_finite_stable U.ker F hF
  have hq : (q : E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hInt := isIntegral_quotient_inverse_det_of_unipotent_conjugacy q hq U F hU hF hH hConj hKer
  exact nilpotent_eq_zero_of_integral_quotient_inverse_det q g d hq1 U F hF hH
    hDetF hDetK hDimV hDimK hInt

end DotTwoMerel

end Src_DotTwoNilpotentQuotientDetCloseDraft

section Src_DotTwoNumberFieldCompletedDVRIntMapDraft

open scoped NumberField
namespace DotTwoMerel
noncomputable section

theorem exists_numberFieldCompletedDVR_with_intMap {L : Type} [Field L] [NumberField L]
    (P : Ideal (𝓞 L)) [P.IsMaximal] (p : ℕ) (hp : p.Prime) (hpP : (p : 𝓞 L) ∈ P) :
    ∃ C : NumberFieldCompletedDVR L P p,
      letI : CommRing C.R := C.rRing
      letI : IsDomain C.R := C.rDomain
      letI : IsDiscreteValuationRing C.R := C.rDVR
      letI : IsLocalRing C.R := inferInstance
      letI : Field C.F := C.fField
      letI : Algebra C.R C.F := C.fAlgebra
      ∃ iR : 𝓞 L →+* C.R,
        (∀ z : 𝓞 L, algebraMap C.R C.F (iR z) = C.embed (z : L)) ∧
        (∀ z : 𝓞 L, z ∉ P → IsUnit (iR z)) ∧
        (∀ z : 𝓞 L, C.residueEquiv (IsLocalRing.residue C.R (iR z)) = Ideal.Quotient.mk P z) := by
  let O := 𝓞 L
  let D := Localization.AtPrime P
  letI : IsDiscreteValuationRing D :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O (NeZero.ne P) D
  let R := AdicCompletion (IsLocalRing.maximalIdeal D) D
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible D
  obtain ⟨hDom, hDVR, hComp, _, _, _⟩ :=
    IsDiscreteValuationRing.adicCompletion_isDomain_isDiscreteValuationRing_isAdicComplete D π hπ
  letI : IsDomain R := hDom
  letI : IsDiscreteValuationRing R := hDVR
  letI : IsAdicComplete (IsLocalRing.maximalIdeal R) R := hComp
  letI : HenselianLocalRing R :=
    { toIsLocalRing := inferInstance
      is_henselian := fun q hq a ha hder =>
        HenselianRing.is_henselian q hq a ha
          (hder.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R))) }
  let F := FractionRing R
  let ofO : O →+* F := (algebraMap R F).comp ((algebraMap D R).comp (algebraMap O D))
  have hOD : Function.Injective (algebraMap O D) :=
    IsLocalization.injective D P.primeCompl_le_nonZeroDivisors
  have hDR : Function.Injective (algebraMap D R) :=
    AdicCompletion.of_injective (IsLocalRing.maximalIdeal D) D
  have ho : Function.Injective ofO :=
    (IsFractionRing.injective R F).comp (hDR.comp hOD)
  let a : L →+* F := IsFractionRing.lift (K := L) ho
  letI : CharZero F := charZero_of_injective_ringHom a.injective
  let k := O ⧸ P
  letI : Field k := Ideal.Quotient.field P
  let eD : k ≃+* IsLocalRing.ResidueField D :=
    RingEquiv.ofBijective (algebraMap k P.ResidueField) (P.bijective_algebraMap_quotient_residueField)
  let eR : IsLocalRing.ResidueField D ≃+* IsLocalRing.ResidueField R :=
    RingEquiv.ofBijective (IsLocalRing.ResidueField.map (algebraMap D R))
      (AdicCompletion.residueField_map_bijective D)
  let ek : IsLocalRing.ResidueField R ≃+* k := (eD.trans eR).symm
  let _ : Finite k := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne P)
  let _ : Finite (IsLocalRing.ResidueField R) := Finite.of_injective ek ek.injective
  have hp0 : (p : k) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hpP
  letI : CharP (IsLocalRing.ResidueField R) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    apply ek.injective
    simpa only [map_natCast, map_zero] using hp0)
  let C : NumberFieldCompletedDVR L P p := { R := R, F := F, embed := a, residueEquiv := ek }
  let iR : 𝓞 L →+* R := (algebraMap D R).comp (algebraMap (𝓞 L) D)
  refine ⟨C, iR, ?_, ?_, ?_⟩
  · intro z
    change ofO z = a (algebraMap O L z)
    exact (IsFractionRing.lift_algebraMap ho z).symm
  · intro z hz
    change IsUnit (algebraMap D R (algebraMap O D z))
    exact ((IsLocalization.AtPrime.isUnit_to_map_iff D P z).mpr hz).map (algebraMap D R)
  · intro z
    change (eD.trans eR).symm (IsLocalRing.residue R (algebraMap D R (algebraMap O D z))) =
      Ideal.Quotient.mk P z
    apply (eD.trans eR).injective
    rw [RingEquiv.apply_symm_apply]
    change IsLocalRing.residue R (algebraMap D R (algebraMap O D z)) =
      IsLocalRing.ResidueField.map (algebraMap D R) (algebraMap k P.ResidueField (Ideal.Quotient.mk P z))
    rw [Ideal.algebraMap_quotient_residueField_mk,
      IsScalarTower.algebraMap_apply O D P.ResidueField, IsLocalRing.ResidueField.algebraMap_eq,
      IsLocalRing.ResidueField.map_residue]
end
end DotTwoMerel

end Src_DotTwoNumberFieldCompletedDVRIntMapDraft

section Src_DotTwoTamePort030

universe u

open TensorProduct

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R S] [Algebra R B]

variable (R) in

def AlgHom.equalizerRestrictScalars [Algebra S A] [Algebra S B]
    [IsScalarTower R S A] [IsScalarTower R S B]
    (f g : A →ₐ[S] B) :
    AlgHom.equalizer (f.restrictScalars R) (g.restrictScalars R) ≃ₐ[R]
      AlgHom.equalizer f g :=
  AlgEquiv.refl

@[simp]
lemma AlgHom.equalizerRestrictScalars_symm_apply [Algebra S A] [Algebra S B]
    [IsScalarTower R S A] [IsScalarTower R S B]
    (f g : A →ₐ[S] B) (x) :
    (AlgHom.equalizerRestrictScalars R f g).symm x = x :=
  rfl

end Src_DotTwoTamePort030

section Src_DotTwoTamePort033

open TensorProduct
universe u
namespace Algebra
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

lemma exists_etale_isFiniteSplit [Module.Finite R A] [Algebra.Etale R A]
    (p : PrimeSpectrum R) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S),
      Algebra.Etale R S ∧
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) ∧
      Algebra.IsFiniteSplit S (S ⊗[R] A) := by
  have : Module.FinitePresentation R A :=
    Module.FinitePresentation.of_finite_of_finitePresentation R A
  obtain ⟨r, hr, hn⟩ := Algebra.exists_cover_rankAtStalk_eq A p.asIdeal
  obtain ⟨p', hp'⟩ : p ∈ Set.range
      (PrimeSpectrum.comap (algebraMap R (Localization.Away r))) := by
    rwa [PrimeSpectrum.localization_away_comap_range _ r]
  obtain ⟨S, _, _, _, _, _, hS⟩ :=
    Algebra.IsFiniteSplit.exists_tensorProduct_of_etale hn
  obtain ⟨q, hq⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := S) p'
  let : Algebra R S := Algebra.compHom S (algebraMap R (Localization.Away r))
  have : IsScalarTower R (Localization.Away r) S := IsScalarTower.of_algebraMap_eq' rfl
  refine ⟨S, inferInstance, inferInstance,
    Algebra.Etale.comp R (Localization.Away r) S, ?_, ?_⟩
  · refine ⟨q, ?_⟩
    rw [IsScalarTower.algebraMap_eq R (Localization.Away r) S, PrimeSpectrum.comap_comp]
    exact (congrArg (PrimeSpectrum.comap (algebraMap R (Localization.Away r))) hq).trans hp'
  · exact IsFiniteSplit.of_algEquiv
      (S := S ⊗[Localization.Away r] (Localization.Away r ⊗[R] A))
      (TensorProduct.cancelBaseChange R (Localization.Away r) S S A)

end Algebra

end Src_DotTwoTamePort033

section Src_DotTwoTateFixedKernelTransportDraft

namespace DotTwoMerel

universe u i

noncomputable section


def stablePointSubgroupEnd {B : Type u} [AddCommGroup B] (S : AddSubgroup B)
    (b : B →+ B) (hb : ∀ x ∈ S, b x ∈ S) : S →+ S where
  toFun x := ⟨b x.1, hb x.1 x.2⟩
  map_zero' := Subtype.ext b.map_zero
  map_add' x y := Subtype.ext (b.map_add x.1 y.1)

section Fixed

variable {B : Type u} [AddCommGroup B] {I : Type i} (act : I → B →+ B)
variable (ℓ : ℕ) [Fact ℓ.Prime]

abbrev fixedTateUnderlyingInclusion :
    TateModule ℓ (fixedTestPointSubgroup act) →ₗ[ℤ_[ℓ]] TateModule ℓ B :=
  TateModule.map ℓ (fixedTestPointSubgroup act).subtype

theorem fixedTateUnderlyingInclusion_injective :
    Function.Injective (fixedTateUnderlyingInclusion act ℓ) := by
  intro x y h
  apply Subtype.ext
  funext n
  exact Subtype.val_injective (congrArg (fun z : TateModule ℓ B => (z : ℕ → B) n) h)

def fixedTateKernelEquiv (u : Module.End ℤ_[ℓ] (TateModule ℓ B))
    (hu : ∀ x : TateModule ℓ B, x ∈ u.ker ↔ ∀ σ, TateModule.map ℓ (act σ) x = x) :
    TateModule ℓ (fixedTestPointSubgroup act) ≃ₗ[ℤ_[ℓ]] ↥u.ker :=
  (LinearEquiv.ofInjective _ (fixedTateUnderlyingInclusion_injective act ℓ)).trans
    (LinearEquiv.ofEq _ _ (by
      ext x
      exact (mem_range_fixedTate_subtype_iff act ℓ x).trans (hu x).symm))

theorem fixedTateKernelEquiv_coe (u : Module.End ℤ_[ℓ] (TateModule ℓ B))
    (hu : ∀ x : TateModule ℓ B, x ∈ u.ker ↔ ∀ σ, TateModule.map ℓ (act σ) x = x)
    (x : TateModule ℓ (fixedTestPointSubgroup act)) :
    ((fixedTateKernelEquiv act ℓ u hu x : u.ker) : TateModule ℓ B) =
      fixedTateUnderlyingInclusion act ℓ x := rfl

theorem fixedTateKernel_stable
    (u : Module.End ℤ_[ℓ] (TateModule ℓ B))
    (hu : ∀ x : TateModule ℓ B, x ∈ u.ker ↔ ∀ σ, TateModule.map ℓ (act σ) x = x)
    (b : B →+ B) (hb : ∀ y ∈ fixedTestPointSubgroup act, b y ∈ fixedTestPointSubgroup act) :
    u.ker ≤ u.ker.comap (TateModule.map ℓ b) := by
  intro y hy
  let e := fixedTateKernelEquiv act ℓ u hu
  obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
  let c := stablePointSubgroupEnd (fixedTestPointSubgroup act) b hb
  have hco : fixedTateUnderlyingInclusion act ℓ x = y := congrArg Subtype.val hx
  have he : ((e (TateModule.map ℓ c x) : u.ker) : TateModule ℓ B) = TateModule.map ℓ b y := by
    calc
      _ = fixedTateUnderlyingInclusion act ℓ (TateModule.map ℓ c x) := rfl
      _ = TateModule.map ℓ b (fixedTateUnderlyingInclusion act ℓ x) := rfl
      _ = _ := congrArg (TateModule.map ℓ b) hco
  change TateModule.map ℓ b y ∈ u.ker
  exact (congrArg (fun z : TateModule ℓ B => z ∈ u.ker) he).mp
    (e (TateModule.map ℓ c x)).2

theorem fixedTateKernelEquiv_natural
    (u : Module.End ℤ_[ℓ] (TateModule ℓ B))
    (hu : ∀ x : TateModule ℓ B, x ∈ u.ker ↔ ∀ σ, TateModule.map ℓ (act σ) x = x)
    (b : B →+ B) (hb : ∀ y ∈ fixedTestPointSubgroup act, b y ∈ fixedTestPointSubgroup act)
    (hk : u.ker ≤ u.ker.comap (TateModule.map ℓ b)) :
    (fixedTateKernelEquiv act ℓ u hu).toLinearMap.comp
        (TateModule.map ℓ (stablePointSubgroupEnd (fixedTestPointSubgroup act) b hb)) =
      ((TateModule.map ℓ b).restrict hk).comp (fixedTateKernelEquiv act ℓ u hu).toLinearMap := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

end Fixed
end
end DotTwoMerel

end Src_DotTwoTateFixedKernelTransportDraft

section Src_DotTwoTorsionCardPowDraft

namespace DotTwoMerel
theorem exists_torsion_card_pow_of_prime_surjective
    (l : ℕ) [Fact l.Prime] {A : Type*} [AddCommGroup A]
    [Finite (Submodule.torsionBy ℤ A ((l ^ 1 : ℕ) : ℤ))]
    (hsurj : Function.Surjective (fun x : A => l • x)) :
    ∃ r : ℕ, ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ A ((l ^ n : ℕ) : ℤ)) = (l ^ n) ^ r := by
  let T (n : ℕ) := Submodule.torsionBy ℤ A ((l ^ n : ℕ) : ℤ)
  letI : Finite (T 1) := inferInstanceAs (Finite (Submodule.torsionBy ℤ A ((l ^ 1 : ℕ) : ℤ)))
  letI mInst : Module (ZMod l) (T 1) := AddCommGroup.zmodModule (fun x => Subtype.ext (by
    change l • (x : A) = 0
    simpa only [pow_one, natCast_zsmul] using (Submodule.mem_torsionBy_iff _ _).mp x.property))
  letI fInst : Module.Finite (ZMod l) (T 1) := Module.Finite.of_finite
  let r := Module.finrank (ZMod l) (T 1)
  have h1 : Nat.card (T 1) = l ^ r := by
    have hcard : Nat.card (T 1) = Nat.card (ZMod l) ^ r :=
      @Module.natCard_eq_pow_finrank (ZMod l) (T 1)
        (inferInstance : DivisionRing (ZMod l)) (inferInstance : AddCommGroup (T 1)) mInst fInst
    simpa only [Nat.card_zmod] using hcard
  refine ⟨r, ?_⟩
  intro n
  induction n with
  | zero =>
      have hz (x : T 0) : x = 0 := Subtype.ext (by
        change (x : A) = 0
        simpa only [pow_zero, Nat.cast_one, one_smul] using (Submodule.mem_torsionBy_iff _ _).mp x.property)
      letI : Subsingleton (T 0) := ⟨fun x y => (hz x).trans (hz y).symm⟩
      change Nat.card (T 0) = (l ^ 0) ^ r
      simp
  | succ n ih =>
      let f := TateModule.mulP l A n
      have hf : Function.Surjective f := by
        intro x
        obtain ⟨y, hy⟩ := hsurj x.val
        have hyZ : (l : ℤ) • y = x.val := by simpa only [natCast_zsmul] using hy
        refine ⟨⟨y, (Submodule.mem_torsionBy_iff _ _).mpr ?_⟩, Subtype.ext hyZ⟩
        rw [pow_succ, Nat.cast_mul, mul_smul, hyZ]
        exact (Submodule.mem_torsionBy_iff _ _).mp x.property
      have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
      rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv,
        Nat.card_congr (TateModule.kerMulPEquiv l A n), ih, h1] at h
      simpa only [pow_succ l n, mul_pow] using h
end DotTwoMerel

end Src_DotTwoTorsionCardPowDraft

section Src_DotTwoTorusDimensionLower

noncomputable section
open Polynomial
open scoped nonZeroDivisors LaurentPolynomial

namespace DotTwoMerel

theorem ringKrullDim_laurent_lower (R : Type*) [CommRing R] [IsDomain R] :
    ringKrullDim R + 1 ≤ ringKrullDim (LaurentPolynomial R) := by
  let φ : LaurentPolynomial R →ₐ[R] R := AddMonoidAlgebra.lift R R ℤ 1
  have hφT : φ (LaurentPolynomial.T 1) = 1 := by
    change AddMonoidAlgebra.lift R R ℤ 1 (AddMonoidAlgebra.single 1 1) = 1
    rw [AddMonoidAlgebra.lift_single, MonoidHom.one_apply, one_smul]
  have hsurj : Function.Surjective φ := fun r => ⟨algebraMap R _ r, φ.commutes r⟩
  have hne : (LaurentPolynomial.T 1 - 1 : LaurentPolynomial R) ≠ 0 := by
    refine sub_ne_zero.mpr (fun h => ?_)
    have hd := congrArg LaurentPolynomial.degree h
    rw [LaurentPolynomial.degree_T, ← LaurentPolynomial.T_zero, LaurentPolynomial.degree_T] at hd
    exact one_ne_zero (WithBot.coe_injective hd)
  have hr : (LaurentPolynomial.T 1 - 1 : LaurentPolynomial R) ∈
      nonZeroDivisors (LaurentPolynomial R) := mem_nonZeroDivisors_of_ne_zero hne
  have hφzero : φ (LaurentPolynomial.T 1 - 1) = 0 := by
    rw [map_sub, hφT, map_one, sub_self]
  exact ringKrullDim_succ_le_of_surjective φ.toRingHom hsurj hr hφzero

theorem splitTorusAlgebra_dim_lower (k : Type*) [Field k] (r : ℕ) :
    (r : WithBot ℕ∞) ≤ ringKrullDim (AddMonoidAlgebra k (Fin r → ℤ)) := by
  induction r with
  | zero =>
    let e : AddMonoidAlgebra k (Fin 0 → ℤ) ≃+* k := AddMonoidAlgebra.uniqueRingEquiv (Fin 0 → ℤ)
    rw [ringKrullDim_eq_of_ringEquiv e, ringKrullDim_eq_zero_of_field]
    norm_num
  | succ r ih =>
    let e1 : (Fin (r + 1) → ℤ) ≃+ ℤ × (Fin r → ℤ) :=
      { (Fin.consEquiv fun _ : Fin (r + 1) => ℤ).symm with map_add' := fun f g => rfl }
    let E : AddMonoidAlgebra k (Fin (r + 1) → ℤ) ≃+*
      LaurentPolynomial (AddMonoidAlgebra k (Fin r → ℤ)) :=
      (AddMonoidAlgebra.domCongr k k e1).toRingEquiv.trans AddMonoidAlgebra.curryRingEquiv
    rw [ringKrullDim_eq_of_ringEquiv E]
    have h : (↑r : WithBot ℕ∞) + 1 ≤ ringKrullDim (AddMonoidAlgebra k (Fin r → ℤ)) + 1 := by simpa only [add_comm] using add_le_add_right ih 1
    exact (by simpa [Nat.cast_add] using h : (↑(r+1) : WithBot ℕ∞) ≤ ringKrullDim (AddMonoidAlgebra k (Fin r → ℤ)) + 1).trans (ringKrullDim_laurent_lower _)

end DotTwoMerel

end

end Src_DotTwoTorusDimensionLower

section Src_DotTwoTorusNYLL09

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry

variable {K : Type u} [Field K]

structure SemiabelianExtension (G : CommGrp (Over (Spec (CommRingCat.of K)))) where

  torus : CommGrp (Over (Spec (CommRingCat.of K)))

  [torus_isTorus : IsTorus torus]

  quotient : CommGrp (Over (Spec (CommRingCat.of K)))

  [quotient_isAbelian : IsAbelianScheme quotient]

  inclusion : torus ⟶ G

  projection : G ⟶ quotient

  condition : inclusion.hom.hom.hom ≫ projection.hom.hom.hom = 1

  isKernel : IsLimit (Fork.ofι inclusion.hom.hom.hom
    (condition.trans (MonObj.comp_one inclusion.hom.hom.hom).symm))

  projection_smooth : Smooth projection.hom.hom.hom.left

  projection_surjective : Surjective projection.hom.hom.hom.left

instance SemiabelianExtension.torus_isTorus_inst {G : CommGrp (Over (Spec (CommRingCat.of K)))}
    (E : SemiabelianExtension G) : IsTorus E.torus := E.torus_isTorus

instance SemiabelianExtension.quotient_isAbelian_inst
    {G : CommGrp (Over (Spec (CommRingCat.of K)))}
    (E : SemiabelianExtension G) : IsAbelianScheme E.quotient := E.quotient_isAbelian

class IsSemiabelian (G : CommGrp (Over (Spec (CommRingCat.of K)))) : Prop where

  exists_extension : Nonempty (SemiabelianExtension G)

namespace SemiabelianExtension

variable {G : CommGrp (Over (Spec (CommRingCat.of K)))}

theorem isSemiabelian (E : SemiabelianExtension G) : IsSemiabelian G := ⟨⟨E⟩⟩

theorem inclusion_mono (E : SemiabelianExtension G) : Mono E.inclusion.hom.hom.hom :=
  Fork.IsLimit.mono E.isKernel

theorem point_exact (E : SemiabelianExtension G) (T : Over (Spec (CommRingCat.of K))) :
    Set.range (fun f : T ⟶ E.torus.X => f ≫ E.inclusion.hom.hom.hom) =
      {g : T ⟶ G.X | g ≫ E.projection.hom.hom.hom = 1} := by
  ext g
  constructor
  · rintro ⟨f, rfl⟩
    change (f ≫ E.inclusion.hom.hom.hom) ≫ E.projection.hom.hom.hom = 1
    rw [Category.assoc, E.condition, MonObj.comp_one]
  · intro hg
    let h : g ≫ E.projection.hom.hom.hom = g ≫ (1 : G.X ⟶ E.quotient.X) :=
      hg.trans (MonObj.comp_one g).symm
    exact ⟨Fork.IsLimit.lift E.isKernel g h, Fork.IsLimit.lift_ι' E.isKernel g h⟩

theorem smooth (E : SemiabelianExtension G) : Smooth G.X.hom := by
  have : Smooth E.projection.hom.hom.hom.left := E.projection_smooth
  have h : Smooth (E.projection.hom.hom.hom.left ≫ E.quotient.X.hom) := inferInstance
  rw [Over.w E.projection.hom.hom.hom] at h
  exact h

def baseChange (E : SemiabelianExtension G) {L : Type u} [Field L]
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) :
    SemiabelianExtension ((GroupSchemes.baseChange f).obj G) where
  torus := (GroupSchemes.baseChange f).obj E.torus
  quotient := (GroupSchemes.baseChange f).obj E.quotient
  inclusion := (GroupSchemes.baseChange f).map E.inclusion
  projection := (GroupSchemes.baseChange f).map E.projection
  condition := by
    exact ((Over.pullback f).map_comp E.inclusion.hom.hom.hom
      E.projection.hom.hom.hom).symm.trans
        ((congrArg (Over.pullback f).map E.condition).trans ((Over.pullback f).map_one))
  isKernel := by
    have h := isLimitForkMapOfIsLimit (Over.pullback f)
      (E.condition.trans (MonObj.comp_one E.inclusion.hom.hom.hom).symm) E.isKernel
    refine Fork.isLimitOfIsos _ h _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans
        ((Over.pullback f).map_one.symm.trans (Category.comp_id _).symm)
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  projection_smooth := MorphismProperty.of_isPullback
    (overPullback_map_isPullback f E.projection.hom.hom.hom).flip E.projection_smooth
  projection_surjective := MorphismProperty.of_isPullback
    (overPullback_map_isPullback f E.projection.hom.hom.hom).flip E.projection_surjective

end SemiabelianExtension

namespace IsSemiabelian

variable {G : CommGrp (Over (Spec (CommRingCat.of K)))}

instance smooth [IsSemiabelian G] : Smooth G.X.hom := by
  obtain ⟨E⟩ := exists_extension (G := G)
  exact E.smooth

instance baseChange {L : Type u} [Field L]
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) [IsSemiabelian G] :
    IsSemiabelian ((GroupSchemes.baseChange f).obj G) := by
  obtain ⟨E⟩ := exists_extension (G := G)
  exact (E.baseChange f).isSemiabelian

end IsSemiabelian

end AlgebraicGeometry

end

end Src_DotTwoTorusNYLL09

section Src_DotTwoTorusNYLL12

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

namespace GroupSchemes

instance splitTorus_connectedSpace (K : Type u) [Field K] (r : ℕ) :
    ConnectedSpace (splitTorus K r).X.left := by
  change ConnectedSpace (Spec (CommRingCat.of (splitTorusAlgebra K r)))
  infer_instance

end GroupSchemes

variable {K : Type u} [Field K] {G : CommGrp (Over (Spec (CommRingCat.of K)))}

namespace IsSplitTorus

instance smooth [IsSplitTorus G] : Smooth G.X.hom := by
  obtain ⟨r, ⟨e⟩⟩ := exists_split (G := G)
  exact GroupSchemes.property_of_overIso (@Smooth)
    ((CommGrp.forget _).mapIso e.symm)
    (inferInstanceAs (Smooth (GroupSchemes.splitTorus K r).X.hom))

end IsSplitTorus

namespace IsTorus

instance smooth [IsTorus G] : Smooth G.X.hom := by
  let Ω := AlgebraicClosure K
  let f : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  have : Surjective f := ⟨fun y => ⟨default, Subsingleton.elim _ y⟩⟩
  have : IsSplitTorus ((GroupSchemes.baseChange f).obj G) := geometric_split Ω f
  have h : Smooth (pullback.snd G.X.hom f) :=
    inferInstanceAs (Smooth ((GroupSchemes.baseChange f).obj G).X.hom)
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (IsPullback.of_hasPullback G.X.hom f).flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ h

instance connectedSpace [IsTorus G] : ConnectedSpace G.X.left := by
  let Ω := AlgebraicClosure K
  let f : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  have : Surjective f := ⟨fun y => ⟨default, Subsingleton.elim _ y⟩⟩
  obtain ⟨r, hr⟩ := exists_geometric_split (G := G)
  obtain ⟨e⟩ := hr Ω f
  let a := (CommGrp.forget _ ⋙ Over.forget _).mapIso e
  have : ConnectedSpace ↥(pullback G.X.hom f : Scheme.{u}) :=
    a.hom.homeomorph.connectedSpace_iff.mpr
      (inferInstanceAs (ConnectedSpace (GroupSchemes.splitTorus Ω r).X.left))
  let q : (pullback G.X.hom f : Scheme.{u}) ⟶ G.X.left := pullback.fst G.X.hom f
  exact q.surjective.connectedSpace q.continuous

instance geometricallyConnected [IsTorus G] : GeometricallyConnected G.X.hom := by
  constructor
  apply (geometrically_iff_of_isClosedUnderIsomorphisms
    (P := fun X : Scheme.{u} => ConnectedSpace X) (f := G.X.hom)).mpr
  intro L _ f
  exact inferInstanceAs (ConnectedSpace ((GroupSchemes.baseChange f).obj G).X.left)

end IsTorus

end AlgebraicGeometry

end

end Src_DotTwoTorusNYLL12
