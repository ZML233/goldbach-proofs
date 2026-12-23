import Conjectures.Erdos.MerelEndomorphismRank.Family
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Localization.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Skeleton
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.Tactic.Choose
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Conjectures.Erdos.MerelMaximalWeil.M004
import Conjectures.Erdos.MerelMaximalWeil.M008
import Conjectures.Erdos.MerelMaximalWeil.M009
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M021
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M023
import Conjectures.Erdos.MerelMaximalWeil.M029
import Conjectures.Erdos.MerelMaximalWeil.M030
import Conjectures.Erdos.MerelMaximalWeil.M032
import Conjectures.Erdos.MerelMaximalWeil.M033
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M039
import Conjectures.Erdos.MerelMaximalWeil.M040
import Conjectures.Erdos.MerelMaximalWeil.M041
import Conjectures.Erdos.MerelMaximalWeil.M042
import Conjectures.Erdos.MerelMaximalWeil.M118

section Src_DotTwoActualFrobeniusResultantDraft

open CategoryTheory AlgebraicGeometry Polynomial
open scoped BigOperators

namespace DotTwoActualFrobeniusResultant

open DotTwoCoprimeSplitResultant DotTwoConvolutionGrid DotTwoDegreeMeasure
open DotTwoFrobeniusKernel DotTwoQuadraticCoefficient

theorem exists_finrank_eq_resultant
    {K : Type} [Field K] [Fintype K] {A : Over (Spec (.of K))}
    (G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ A))
    (hA : MerelFD.IsAV A G) {g : ℕ} (hg : 1 ≤ g)
    (hdim : topologicalKrullDim A.left = g) (F : A ⟶ A)
    (hF : FrobLocal.FrobOnPoints F) (y : A.left) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = 2 * g ∧
      ∀ R : ℤ[X], IsFinite (geomEval G F R).left ∧ Etale (geomEval G F R).left →
        ((geomEval G F R).left.finrank y : ℚ) =
          (P.map (Int.castRingHom ℚ)).resultant (R.map (Int.castRingHom ℚ)) := by
  classical
  let _ := G A
  letI : IsProper A.hom := hA.1
  letI : GeometricallyConnected A.hom := hA.2.2.1
  letI : Smooth A.hom := hA.2.1
  letI : AlgebraicGeometry.IsReduced A.left :=
    MerelFD.Rigidity.reduced_of_smooth A.hom (fun R _ _ _ => FrobLocal.smooth_reduced K R)
  obtain ⟨P, hPm, hPg, hPe⟩ := Conjectures.Erdos.MerelFrobeniusDegree
    K g hg A G hA hdim F hF
  refine ⟨P, hPm, hPg, fun R hR => ?_⟩
  let law : MerelFD.Intersection.PointLaw A := ⟨G, hA.2.2.2⟩
  obtain ⟨W, hW, hQ, D, T, hn, h0, he, hp, hGeom⟩ :=
    DotTwoFullPolarization.finiteFieldForm (AlgebraicClosure K) law hdim y
  letI := hW
  letI := hQ
  let dFn (f : A ⟶ A) : ℚ := T (fun _ => D f) / T (fun _ => D (𝟙 A))
  let δ (S : ℤ[X]) : ℚ := dFn (geomEval G F S)
  let L : Family := fun n =>
    diagonalPolynomial D T (𝟙 A) (fun i : Fin (n + 1) => (End.of F ^ i.val).asHom)
  have hL : Computes L δ := by
    intro n a
    have hcoeff : fromCoefficients a = Polynomial.ofFn (n + 1) a :=
      (Polynomial.ofFn_eq_sum_monomial a).symm
    change _ = T (fun _ => D (geomEval G F (fromCoefficients a))) / T (fun _ => D (𝟙 A))
    rw [hcoeff, geomEval_ofFn G F]
    exact eval_diagonalPolynomial D T (𝟙 A) h0 he hp _ a
  have hGeom' (f : A ⟶ A) (hf : IsFinite f.left ∧ Etale f.left) :
      dFn f = (f.left.finrank y : ℚ) := hGeom f hf
  let q := Fintype.card K
  have hq : 0 < q := Fintype.card_pos
  have hGrid : MultiplicativeOnGrid q δ := by
    apply multiplicativeOnGrid_of_pos_coprime
    intro B C a b hBa hCb _ _ ha hb
    exact degreeFn_mul_pos G hA F hF y dFn hGeom' B C a b hBa hCb ha hb
  have hEval (S : ℤ[X]) : measure L (S.map (Int.castRingHom ℚ)) = δ S := by
    rw [measure_eq_at L hL _ S.natDegree Polynomial.natDegree_map_le]
    simpa only [Polynomial.coeff_map, Int.coe_castRingHom, Algebra.algebraMap_self,
      RingHom.id_apply] using aeval_int_coeff (K := ℚ) L hL S S.natDegree le_rfl
  have hMul (B C : ℤ[X]) : δ (B * C) = δ B * δ C := by
    calc
      _ = measure L ((B * C).map (Int.castRingHom ℚ)) := (hEval _).symm
      _ = _ := by rw [Polynomial.map_mul, measure_mul L hL q hq hGrid, hEval, hEval]
  have hScale (c : ℤ) : D (c • (𝟙 A : A ⟶ A)) = (c : ℚ) ^ 2 • D (𝟙 A) := by
    have hs := quadratic_sum_zsmul D h0 he hp (fun _ : Unit => (𝟙 A : A ⟶ A))
      (fun _ : Unit => c)
    simpa only [Fintype.sum_prod_type, Fintype.sum_unique, quarterPolar_self D h0 hp, pow_two]
      using hs
  have hConst (c : ℤ) : δ (Polynomial.C c) = (c : ℚ) ^ (2 * g) := by
    change T (fun _ => D (geomEval G F (Polynomial.C c))) / T (fun _ => D (𝟙 A)) = _
    rw [geomEval_C G F c, hScale, T.map_smul_univ]
    simp only [RingHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← pow_mul, mul_div_cancel_right₀ _ hn]
  let Pq := P.map (Int.castRingHom ℚ)
  have hPq : Pq.natDegree = 2 * g :=
    (Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) P).trans hPg
  have hEverySplit (m : ℕ) (a : Fin (m + 1) → ℕ) :
      δ (splitPolynomial (progressionInt q a)) =
        progression q a 0 ^ Pq.natDegree * ∏ i : Fin m, Pq.eval (progression q a i.succ) := by
    let Dm : ℤ[X] →* ℚ :=
      { toFun := δ
        map_one' := by simpa using hConst 1
        map_mul' := hMul }
    have hCa : Dm (Polynomial.C (progressionInt q a 0)) =
        progression q a 0 ^ Pq.natDegree := by
      change δ (Polynomial.C (progressionInt q a 0)) = _
      rw [hConst, hPq]
      simp [progressionInt, progression]
    have hLine (i : Fin m) :
        Dm (Polynomial.X - Polynomial.C (progressionInt q a i.succ)) =
          Pq.eval (progression q a i.succ) := by
      let b := 1 + q * a i.succ
      have hb : b.Coprime q :=
        (Nat.coprime_add_mul_left_left 1 q (a i.succ)).2 (Nat.coprime_one_left q)
      have hbz : progressionInt q a i.succ = (b : ℤ) := by
        simp [b, progressionInt]
      have hbq : progression q a i.succ = (b : ℚ) := by
        simp [b, progression]
      rw [hbz, hbq]
      change δ (Polynomial.X - Polynomial.C (b : ℤ)) = _
      have hline := degreeFn_line G hA F hF y dFn hGeom' P
        (fun f => by simp only [dFn, he]) (fun n hn => hPe n hn y) b hb
      calc
        _ = ((P.eval (b : ℤ) : ℤ) : ℚ) := hline
        _ = _ := by
          simpa only [Pq, Int.coe_castRingHom, Int.cast_natCast] using
            (Polynomial.eval_map_apply (p := P) (f := Int.castRingHom ℚ) (b : ℤ)).symm
    change Dm (splitPolynomial (progressionInt q a)) = _
    rw [splitPolynomial, map_mul, map_prod, hCa]
    simp only [hLine]
  exact (hGeom' _ hR).symm.trans
    (integerDegree_eq_resultant_of_split_grid L hL q hq Pq
      (hPq.symm ▸ even_two_mul g) hEverySplit R)

theorem exists_kernel_eq_resultant
    {K : Type} [Field K] [Fintype K] {A : Over (Spec (.of K))}
    (G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ A))
    (hA : MerelFD.IsAV A G) {g : ℕ} (hg : 1 ≤ g)
    (hdim : topologicalKrullDim A.left = g) (F : A ⟶ A)
    (hF : FrobLocal.FrobOnPoints F) (y : A.left) (p : ℕ) [CharP K p] :
    let _ := G (MerelFD.testObj K)
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = 2 * g ∧
      ∃ u : AddMonoid.End (MerelFD.testObj K ⟶ A),
        (∀ (i : ℕ) (x : MerelFD.testObj K ⟶ A), x ≫ (End.of F ^ i).asHom = (u ^ i) x) ∧
        ∀ R : ℤ[X], ¬ (p : ℤ) ∣ R.coeff 0 →
          (Nat.card (aeval u R).ker : ℚ) =
            (P.map (Int.castRingHom ℚ)).resultant (R.map (Int.castRingHom ℚ)) := by
  let _ := G (MerelFD.testObj K)
  obtain ⟨P, hm, hd, hr⟩ := exists_finrank_eq_resultant G hA hg hdim F hF y
  obtain ⟨u, hu⟩ := MerelFD.frobActs G hA (End.of F) hF
  refine ⟨P, hm, hd, u, hu, fun R hR => ?_⟩
  have hf := geomEval_finiteEtale G hA F hF p R hR
  rw [kernel_card G hA F y u hu R hf, hr R hf]

end DotTwoActualFrobeniusResultant

end Src_DotTwoActualFrobeniusResultantDraft

section Src_DotTwoAffineCharacterRankDraft

open WithConv
open scoped TensorProduct

namespace DotTwoMerel
noncomputable section

variable {k H H' : Type*} [CommRing k] [CommRing H] [CommRing H']
  [HopfAlgebra k H] [HopfAlgebra k H']

abbrev AffineCharacter (k H : Type*) [CommRing k] [CommRing H]
    [HopfAlgebra k H] := Additive (GroupLike k H)

def affineGroupLikeMap (f : H →ₐc[k] H') : GroupLike k H →* GroupLike k H' where
  toFun g := ⟨f g.val, IsGroupLikeElem.map f g.isGroupLikeElem_val⟩
  map_one' := by
    apply GroupLike.val_injective
    change f 1 = 1
    exact map_one f
  map_mul' g h := by
    apply GroupLike.val_injective
    change f (g.val * h.val) = f g.val * f h.val
    exact map_mul f _ _

def affineCharacterMap (f : H →ₐc[k] H') :
    AffineCharacter k H →ₗ[ℤ] AffineCharacter k H' :=
  (affineGroupLikeMap f).toAdditive.toIntLinearMap

theorem affineCharacterMap_id :
    affineCharacterMap (BialgHom.id k H) = LinearMap.id := by
  ext x
  rfl

theorem affineCharacterMap_comp (f g : H →ₐc[k] H) :
    affineCharacterMap (f.comp g) = (affineCharacterMap f).comp (affineCharacterMap g) := by
  ext x
  rfl

theorem affineCharacterMap_add_of_conv {f g a : H →ₐc[k] H}
    (ha : toConv a.toAlgHom = toConv f.toAlgHom * toConv g.toAlgHom) :
    affineCharacterMap a = affineCharacterMap f + affineCharacterMap g := by
  apply LinearMap.ext
  intro x
  let c := Additive.toMul x
  change Additive.ofMul (affineGroupLikeMap a c) =
    Additive.ofMul (affineGroupLikeMap f c * affineGroupLikeMap g c)
  apply congrArg Additive.ofMul
  apply GroupLike.val_injective
  change a c.val = f c.val * g c.val
  have h := congrArg (fun q : WithConv (H →ₐ[k] H) => q c.val) ha
  simpa only [AlgHom.convMul_apply, c.isGroupLikeElem_val.comul_eq_tmul_self,
    Algebra.TensorProduct.lift_tmul, BialgHom.coe_toAlgHom] using h

def affineCharacterRingHom {S : Type*} [Ring S]
    (F : S → (H →ₐc[k] H)) (hone : F 1 = BialgHom.id k H)
    (hmul : ∀ x y, F (x * y) = (F y).comp (F x))
    (hadd : ∀ x y, toConv (F (x + y)).toAlgHom =
      toConv (F x).toAlgHom * toConv (F y).toAlgHom) :
    Sᵐᵒᵖ →+* Module.End ℤ (AffineCharacter k H) where
  toFun x := affineCharacterMap (F x.unop)
  map_one' := by
    change affineCharacterMap (F 1) = LinearMap.id
    rw [hone, affineCharacterMap_id]
  map_mul' x y := by
    change affineCharacterMap (F (y.unop * x.unop)) = _
    rw [hmul, affineCharacterMap_comp]
    rfl
  map_zero' := by
    change affineCharacterMap (F 0) = 0
    have h := affineCharacterMap_add_of_conv (hadd 0 0)
    have h' : affineCharacterMap (F 0) =
        affineCharacterMap (F 0) + affineCharacterMap (F 0) := by
      simpa only [add_zero] using h
    exact (add_left_cancel ((add_zero (affineCharacterMap (F 0))).trans h')).symm
  map_add' x y := affineCharacterMap_add_of_conv (hadd x.unop y.unop)

theorem affineCharacter_finrank_zero
    {S D : Type*} [Ring S] [DivisionRing D] [Algebra ℚ D]
    [Module.Free ℤ (AffineCharacter k H)] [Module.Finite ℤ (AffineCharacter k H)]
    (f : Sᵐᵒᵖ →+* Module.End ℤ (AffineCharacter k H))
    (e : D ≃ₐ[ℚ] (ℚ ⊗[ℤ] S)) {g : ℕ} (hg : 0 < g)
    (hD : Module.finrank ℚ D = 2 * g)
    (hM : Module.finrank ℤ (AffineCharacter k H) ≤ g) :
    Module.finrank ℤ (AffineCharacter k H) = 0 := by
  let b := (Module.finBasis ℤ (AffineCharacter k H)).baseChange ℚ
  have hQ : Module.finrank ℚ (ℚ ⊗[ℤ] AffineCharacter k H) =
      Module.finrank ℤ (AffineCharacter k H) :=
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  let opE : Dᵐᵒᵖ →ₐ[ℚ] (ℚ ⊗[ℤ] S)ᵐᵒᵖ := e.toAlgHom.op
  exact hQ.symm.trans (toric_character_finrank_zero
    ((MerelToricCharacter.ratOppositeAction f).comp opE) hg hD (hQ.trans_le hM))

theorem affineCharacter_groupLike_eq_one
    [Module.Free ℤ (AffineCharacter k H)] [Module.Finite ℤ (AffineCharacter k H)]
    (hz : Module.finrank ℤ (AffineCharacter k H) = 0) (x : GroupLike k H) : x = 1 := by
  let b := Module.finBasis ℤ (AffineCharacter k H)
  have he : Additive.ofMul x = Additive.ofMul (1 : GroupLike k H) := by
    apply b.equivFun.injective
    funext i
    exact (Nat.not_lt_zero i.val (by simpa only [hz] using i.isLt)).elim
  exact congrArg Additive.toMul he

end
end DotTwoMerel

end Src_DotTwoAffineCharacterRankDraft

section Src_DotTwoChevalleyPort041

section ProofImplementation


universe u

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace

theorem AlgebraicCurve.finite_compl_of_isOpen
    {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [SmoothOfRelativeDimension 1 c] [QuasiCompact c]
    (U : C.Opens) (hU : (U : Set C).Nonempty) :
    ((U : Set C)ᶜ).Finite := by
  classical
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  have : IsNoetherian C := ⟨⟩
  have hη : genericPoint C ∈ U :=
    ((genericPoint_spec C).mem_open_set_iff U.isOpen).mpr (by simpa using hU)
  have hcl : ∀ x ∈ (U : Set C)ᶜ, IsClosed ({x} : Set C) := fun x hx =>
    AlgebraicCurve.isClosed_singleton_of_ne_genericPoint c x (by rintro rfl; exact hx hη)
  obtain ⟨S, hSfin, hSclosed, hSirr, hSU⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible U.isOpen.isClosed_compl
  rw [hSU]
  refine hSfin.sUnion fun t ht => ?_
  have hgen := (hSirr t ht).isGenericPoint_genericPoint (hSclosed t ht)
  set w := (hSirr t ht).genericPoint
  have hwU : w ∈ (U : Set C)ᶜ := by
    rw [hSU]; exact Set.mem_sUnion_of_mem hgen.mem ht
  have ht1 : t = {w} := by
    rw [← hgen.def, (hcl w hwU).closure_eq]
  rw [ht1]
  exact Set.finite_singleton w
end ProofImplementation

end Src_DotTwoChevalleyPort041

section Src_DotTwoEndRingDomain

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct BigOperators
namespace DotTwoMerel
universe v u

section
variable {C : Type u} [Category.{v} C] {B X : C} [HasBinaryProduct B X]
variable (J : ∀ T : C, AddCommGroup (T ⟶ X))
variable (hn : ∀ (T U : C) (a : T ⟶ U) (x y : U ⟶ X),
  a ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (a ≫ x) (a ≫ y))

noncomputable def naturalEndGeomMap
    (z : ↥(naturalAdditiveEndSubring (B := B) J hn)) : (B ⨯ X) ⟶ (B ⨯ X) :=
  prod.lift prod.fst (naturalEndUniversalEvaluation J hn z)

theorem naturalEndGeomMap_injective :
    Function.Injective (naturalEndGeomMap (B := B) J hn) := by
  intro a b h
  apply naturalEndUniversalEvaluation_injective J hn
  simpa [naturalEndGeomMap] using congrArg (fun z => z ≫ prod.snd) h

theorem naturalEndGeomMap_mul (a b : ↥(naturalAdditiveEndSubring (B := B) J hn)) :
    naturalEndGeomMap J hn (a * b) = naturalEndGeomMap J hn b ≫ naturalEndGeomMap J hn a := by
  let _ := J (B ⨯ X)
  obtain ⟨F, rfl⟩ := (naturalAdditiveEndEquiv J hn).surjective a
  obtain ⟨G, rfl⟩ := (naturalAdditiveEndEquiv J hn).surjective b
  apply prod.hom_ext
  · simp [naturalEndGeomMap]
  · simp only [naturalEndGeomMap, prod.lift_snd, Category.assoc]
    change F.1.1 (B ⨯ X) prod.fst (G.1.1 (B ⨯ X) prod.fst prod.snd) =
      prod.lift prod.fst (G.1.1 (B ⨯ X) prod.fst prod.snd) ≫
        F.1.1 (B ⨯ X) prod.fst prod.snd
    simpa using (F.1.2 _ _ (prod.lift prod.fst (G.1.1 (B ⨯ X) prod.fst prod.snd)) prod.fst prod.snd).symm

theorem naturalEndRing_domain_of_epi [Nontrivial ↥(naturalAdditiveEndSubring (B := B) J hn)]
    (hE : ∀ z : ↥(naturalAdditiveEndSubring (B := B) J hn), z ≠ 0 →
      Epi (naturalEndGeomMap J hn z)) :
    IsDomain ↥(naturalAdditiveEndSubring (B := B) J hn) := by
  let _ : NoZeroDivisors ↥(naturalAdditiveEndSubring (B := B) J hn) := by
    constructor
    intro a b hab
    by_cases hb : b = 0
    · exact Or.inr hb
    · left
      let _ := hE b hb
      apply naturalEndGeomMap_injective J hn
      apply (cancel_epi (naturalEndGeomMap J hn b)).mp
      rw [← naturalEndGeomMap_mul, ← naturalEndGeomMap_mul, hab, zero_mul]
  exact NoZeroDivisors.to_isDomain _

end
end DotTwoMerel

end Src_DotTwoEndRingDomain

section Src_DotTwoFrobeniusDegreeZeroDraft

open CategoryTheory AlgebraicGeometry Polynomial

namespace DotTwoFrobeniusDegreeZero

theorem eval_zero_of_degree_evaluations
    {K : Type} [Field K] [Fintype K] {A : Over (Spec (.of K))}
    (G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ A))
    (hA : MerelFD.IsAV A G) {g : ℕ}
    (hdim : topologicalKrullDim A.left = g) (F : A ⟶ A)
    (hF : FrobLocal.FrobOnPoints F) (y : A.left) (P : ℤ[X]) :
    let _ := G A
    (∀ n : ℕ, n.Coprime (Fintype.card K) →
      P.eval (n : ℤ) = ((n • (𝟙 A : A ⟶ A) - F).left.finrank y : ℤ)) →
    P.eval 0 = (Fintype.card K : ℤ) ^ g := by
  classical
  let _ := G A
  intro _ hP
  let _ : IsProper A.hom := hA.1
  let _ : GeometricallyConnected A.hom := hA.2.2.1
  let _ : Smooth A.hom := hA.2.1
  let _ : AlgebraicGeometry.IsReduced A.left :=
    MerelFD.Rigidity.reduced_of_smooth A.hom (fun R _ _ _ => FrobLocal.smooth_reduced K R)
  let law : MerelFD.Intersection.PointLaw A := ⟨G, hA.2.2.2⟩
  have hstalk := MerelFD.Intersection.frobeniusOnStalks_of_affine F
    (fun j _ => FrobLocal.affine_frob F hF j)
  have hpull : MerelFD.HasPullbackData G g F y :=
    MerelFD.Intersection.normalized_degree (AlgebraicClosure K) law hdim F
      (fun I hI n => MerelFD.Intersection.comap_frobenius_pow_baseChange F hstalk I hI n _)
      y (MerelFD.Cube.has_polarization (AlgebraicClosure K) law)
  have hmix := (MerelFD.degreeOfPullbackData G hA F hF y hpull).2
  obtain ⟨c, hc⟩ := hmix 0
  have hL : P.map (Int.castRingHom ℚ) = MerelFD.linePoly (Fintype.card K : ℚ) c := by
    refine MerelFD.eqOfEvalCoprime (Fintype.card_pos (α := K)) _ _ ?_
    intro n hn
    have hLine : (MerelFD.linePoly (Fintype.card K : ℚ) c).eval (n : ℚ) =
        ((n • (𝟙 A : A ⟶ A) - F).left.finrank y : ℚ) := by
      rw [MerelFD.linePoly_eval]
      simpa only [pow_zero, pow_one] using (hc n hn).1
    calc
      _ = ((P.eval (n : ℤ) : ℤ) : ℚ) := by
        simpa only [Int.coe_castRingHom, Int.cast_natCast] using
          (Polynomial.eval_map_apply (p := P) (f := Int.castRingHom ℚ) (n : ℤ))
      _ = _ := by rw [hP n hn, Int.cast_natCast, hLine]
  apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℚ))
  rw [Int.cast_pow, Int.cast_natCast]
  calc
    ((P.eval 0 : ℤ) : ℚ) = (P.map (Int.castRingHom ℚ)).eval 0 := by
      simpa only [Int.coe_castRingHom, Int.cast_zero] using
        (Polynomial.eval_map_apply (p := P) (f := Int.castRingHom ℚ) (0 : ℤ)).symm
    _ = (MerelFD.linePoly (Fintype.card K : ℚ) c).eval 0 :=
      congrArg (Polynomial.eval (0 : ℚ)) hL
    _ = _ := by simp [MerelFD.linePoly_eval, MerelFD.mixed]

theorem det_eq_card_pow_of_degree_charpoly
    {L : Type*} [CommRing L] [Algebra ℚ L] {g q : ℕ}
    (M : Matrix (Fin (2 * g)) (Fin (2 * g)) L) (P : ℤ[X])
    (hM : M.charpoly = (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ L))
    (h0 : P.eval 0 = (q : ℤ) ^ g) :
    M.det = (q : L) ^ g := by
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin,
    (even_two_mul g).neg_one_pow, one_mul, hM, Polynomial.coeff_map,
    Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero, h0]
  simp

end DotTwoFrobeniusDegreeZero

end Src_DotTwoFrobeniusDegreeZeroDraft

section Src_DotTwoIdentityNYLL08

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian
namespace RelativeGroupLaw

section BaseChange

variable {R : Type u} [CommRing R] {R' : Type u} [CommRing R']
variable (ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

def baseChange (G : RelativeGroupLaw R f) : RelativeGroupLaw R' (baseChangeStr ι f) where
  mul t' x y := baseChangePointOfBase ι (G.mul _ (baseChangePointToBase ι x) (baseChangePointToBase
    ι y))
  one t' := baseChangePointOfBase ι (G.one _)
  inv t' x := baseChangePointOfBase ι (G.inv _ (baseChangePointToBase ι x))
  mul_assoc t' x y z := by
    simp only [baseChangePointToBase_ofBase, G.mul_assoc]
  one_mul t' x := by
    simp only [baseChangePointToBase_ofBase, G.one_mul, baseChangePointOfBase_toBase]
  mul_one t' x := by
    simp only [baseChangePointToBase_ofBase, G.mul_one, baseChangePointOfBase_toBase]
  inv_mul_cancel t' x := by
    simp only [baseChangePointToBase_ofBase, G.inv_mul_cancel]
  mul_natural t t' ψ hψ x y := by
    apply Subtype.ext
    apply pullback.hom_ext
    · rw [schemeHomOverComp_coe, baseChangePointOfBase_coe, baseChangePointOfBase_coe,
        Category.assoc,
        pullback.lift_fst, pullback.lift_fst]
      have h := congrArg Subtype.val
        (G.mul_natural (t ≫ ι) (t' ≫ ι) ψ (by rw [← Category.assoc, hψ]) (baseChangePointToBase ι x)
          (baseChangePointToBase ι y))
      rw [schemeHomOverComp_coe] at h
      rw [h, ← baseChangePointToBase_schemeHomOverComp, ← baseChangePointToBase_schemeHomOverComp]
    · rw [schemeHomOverComp_coe, baseChangePointOfBase_coe, baseChangePointOfBase_coe,
        Category.assoc,
        pullback.lift_snd, pullback.lift_snd]
      exact hψ
@[simp]
theorem baseChange_mul (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of R')) (x y : SchemeHomOver t' (baseChangeStr ι f)) :
    (G.baseChange ι).mul t' x y =
      baseChangePointOfBase ι (G.mul _ (baseChangePointToBase ι x) (baseChangePointToBase ι y)) :=
  rfl
@[simp]
theorem baseChange_one (G : RelativeGroupLaw R f) {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of
  R')) :
    (G.baseChange ι).one t' = baseChangePointOfBase ι (G.one _) :=
  rfl
@[simp]
theorem baseChange_inv (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of R')) (x : SchemeHomOver t' (baseChangeStr ι f)) :
    (G.baseChange ι).inv t' x = baseChangePointOfBase ι (G.inv _ (baseChangePointToBase ι x)) :=
  rfl

theorem baseChangePointToBase_mul (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of R')) (x y : SchemeHomOver t' (baseChangeStr ι f)) :
    baseChangePointToBase ι ((G.baseChange ι).mul t' x y) =
      G.mul _ (baseChangePointToBase ι x) (baseChangePointToBase ι y) := by
  rw [baseChange_mul, baseChangePointToBase_ofBase]

theorem baseChangePointToBase_one (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of R')) :
    baseChangePointToBase ι ((G.baseChange ι).one t') = G.one _ := by
  rw [baseChange_one, baseChangePointToBase_ofBase]

theorem baseChangePointToBase_inv (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of R')) (x : SchemeHomOver t' (baseChangeStr ι f)) :
    baseChangePointToBase ι ((G.baseChange ι).inv t' x) = G.inv _ (baseChangePointToBase ι x) := by
  rw [baseChange_inv, baseChangePointToBase_ofBase]

theorem IsCommutative.baseChange {G : RelativeGroupLaw R f} (hG : G.IsCommutative) :
    (G.baseChange ι).IsCommutative := fun t' x y => by
  rw [baseChange_mul, baseChange_mul, hG.mul_comm]

theorem fibre_eq_baseChange (G : RelativeGroupLaw R f) (s : (Spec (CommRingCat.of R) : Scheme.{u}))
  :
    G.fibre s = G.baseChange (basePointInclusion s) :=
  rfl

end BaseChange

section GenericFibre

variable {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

abbrev genericFibreScheme (f : A ⟶ Spec (CommRingCat.of R)) : Scheme.{u} :=
  baseChangeScheme (specGenericFibreInclusion R K) f

abbrev genericFibreStr (f : A ⟶ Spec (CommRingCat.of R)) : genericFibreScheme K f ⟶ Spec
  (CommRingCat.of K) :=
  baseChangeStr (specGenericFibreInclusion R K) f

abbrev genericFibre (G : RelativeGroupLaw R f) : RelativeGroupLaw K (genericFibreStr K f) :=
  G.baseChange (specGenericFibreInclusion R K)

theorem baseChangePointToBase_comp_genericFibreRestrict {B : Scheme.{u}}
    {g : B ⟶ Spec (CommRingCat.of R)} (φ : SchemeHomOver g f)
    {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of K)} (x : SchemeHomOver t' (genericFibreStr K
      g)) :
    baseChangePointToBase (specGenericFibreInclusion R K)
        (NeronModelInfra.schemeHomOverComp x (genericFibreRestrict R K f g φ)) =
      NeronModelInfra.schemeHomOverComp (baseChangePointToBase (specGenericFibreInclusion R K) x) φ
        :=
  baseChangePointToBase_comp_fibreRestrictAlong (specGenericFibreInclusion R K) φ x

end GenericFibre

end RelativeGroupLaw
end GoodReductionJacobian

end

end Src_DotTwoIdentityNYLL08

section Src_DotTwoLevelNativeAction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace DotTwoMerel
noncomputable section
variable {S : Scheme.{0}} (B : Over S) {X : Over S}
variable (J : ∀ T : Over S, AddCommGroup (T ⟶ X))
variable (hn : ∀ (T U : Over S) (a : T ⟶ U) (x y : U ⟶ X),
  a ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (a ≫ x) (a ≫ y))

abbrev levelNativeGroup : CommGrp (Over B.left) :=
  nativeOfNaturalPointGroups (MerelTower.Relative.changeBase B X) (MerelTower.Relative.relGroup B X J) (MerelTower.Relative.natural_group B X J hn)


def levelFamilyArrow (P : NaturalAdditivePointFamily B X J) : (levelNativeGroup B J hn) ⟶ (levelNativeGroup B J hn) :=
  nativeHomOfPointAdd (MerelTower.Relative.changeBase B X) (MerelTower.Relative.relGroup B X J) (MerelTower.Relative.natural_group B X J hn) (MerelTower.Relative.arrow B X P.1.1) (by
    intro T x y
    let _ := (MerelTower.Relative.relGroup B X J) T
    let _ := J (MerelTower.Relative.forget B T)
    change (x + y) ≫ MerelTower.Relative.arrow B X P.1.1 =
      (x ≫ MerelTower.Relative.arrow B X P.1.1) + (y ≫ MerelTower.Relative.arrow B X P.1.1)
    apply (MerelTower.Relative.view B X T).injective
    rw [MerelTower.Relative.post B X P.1.1 P.1.2, MerelTower.Relative.view_plus B X J,
      MerelTower.Relative.view_plus B X J, MerelTower.Relative.post B X P.1.1 P.1.2,
      MerelTower.Relative.post B X P.1.1 P.1.2]
    exact P.2 _ _ _ _)

def levelEndAct (a : ↥(naturalAdditiveEndSubring (B := B) J hn)) : (levelNativeGroup B J hn) ⟶ (levelNativeGroup B J hn) :=
  levelFamilyArrow B J hn ((naturalAdditiveEndEquiv (B := B) J hn).symm a)

theorem levelEndAct_e (P : NaturalAdditivePointFamily B X J) :
    levelEndAct B J hn (naturalAdditiveEndEquiv (B := B) J hn P) = levelFamilyArrow B J hn P := by
  simp only [levelEndAct, Equiv.symm_apply_apply]

theorem relativeView_arrow_univ (f : MerelTower.Family B X) :
    MerelTower.Relative.view B X (MerelTower.Relative.changeBase B X) (MerelTower.Relative.arrow B X f) =
      f _ (MerelTower.Relative.base B (MerelTower.Relative.changeBase B X)) (MerelTower.Relative.view B X (MerelTower.Relative.changeBase B X) (𝟙 (MerelTower.Relative.changeBase B X))) :=
  (MerelTower.Relative.view B X (MerelTower.Relative.changeBase B X)).apply_symm_apply _

theorem levelFamilyArrow_one :
    levelFamilyArrow B J hn (naturalAdditiveFamilyOne (B := B) J) = 𝟙 (levelNativeGroup B J hn) := by
  apply CommGrp.hom_ext
  change MerelTower.Relative.arrow B X (naturalAdditiveFamilyOne (B := B) J).1.1 = 𝟙 (MerelTower.Relative.changeBase B X)
  apply (MerelTower.Relative.view B X (MerelTower.Relative.changeBase B X)).injective
  rw [relativeView_arrow_univ]
  rfl

theorem levelFamilyArrow_mul (P R : NaturalAdditivePointFamily B X J) :
    levelFamilyArrow B J hn (naturalAdditiveFamilyMul J P R) =
      levelFamilyArrow B J hn R ≫ levelFamilyArrow B J hn P := by
  apply CommGrp.hom_ext
  change MerelTower.Relative.arrow B X (naturalAdditiveFamilyMul J P R).1.1 =
    MerelTower.Relative.arrow B X R.1.1 ≫ MerelTower.Relative.arrow B X P.1.1
  apply (MerelTower.Relative.view B X (MerelTower.Relative.changeBase B X)).injective
  simp only [MerelTower.Relative.post B X P.1.1 P.1.2, relativeView_arrow_univ]
  rfl

theorem levelFamilyArrow_add (P R : NaturalAdditivePointFamily B X J) :
    letI : GrpObj (MerelTower.Relative.changeBase B X) := ((levelNativeGroup B J hn)).grp
    (levelFamilyArrow B J hn (naturalAdditiveFamilyAdd J hn P R)).hom.hom.hom =
      (levelFamilyArrow B J hn P).hom.hom.hom * (levelFamilyArrow B J hn R).hom.hom.hom := by
  let _ : GrpObj (MerelTower.Relative.changeBase B X) := ((levelNativeGroup B J hn)).grp
  change MerelTower.Relative.arrow B X (naturalAdditiveFamilyAdd J hn P R).1.1 =
    MerelTower.Relative.arrow B X P.1.1 * MerelTower.Relative.arrow B X R.1.1
  apply (MerelTower.Relative.view B X (MerelTower.Relative.changeBase B X)).injective
  rw [nativeOfNatural_mul (MerelTower.Relative.changeBase B X) (MerelTower.Relative.relGroup B X J) (MerelTower.Relative.natural_group B X J hn)]
  let _ := (MerelTower.Relative.relGroup B X J) (MerelTower.Relative.changeBase B X)
  let _ := J (MerelTower.Relative.forget B (MerelTower.Relative.changeBase B X))
  change MerelTower.Relative.view B X (MerelTower.Relative.changeBase B X) (MerelTower.Relative.arrow B X (naturalAdditiveFamilyAdd J hn P R).1.1) =
    MerelTower.Relative.view B X (MerelTower.Relative.changeBase B X) (MerelTower.Relative.arrow B X P.1.1 + MerelTower.Relative.arrow B X R.1.1)
  rw [MerelTower.Relative.view_plus B X J]
  simp only [relativeView_arrow_univ]
  rfl


theorem levelEndAct_one : levelEndAct B J hn (1 : ↥(naturalAdditiveEndSubring (B := B) J hn)) = 𝟙 (levelNativeGroup B J hn) := by
  have he : (naturalAdditiveEndEquiv (B := B) J hn) (naturalAdditiveFamilyOne (B := B) J) = (1 : ↥(naturalAdditiveEndSubring (B := B) J hn)) := rfl
  rw [← he, levelEndAct_e, levelFamilyArrow_one]

theorem levelEndAct_mul (x y : ↥(naturalAdditiveEndSubring (B := B) J hn)) :
    levelEndAct B J hn (x*y) = levelEndAct B J hn y ≫ levelEndAct B J hn x := by
  obtain ⟨P, rfl⟩ := ((naturalAdditiveEndEquiv (B := B) J hn)).surjective x
  obtain ⟨R, rfl⟩ := ((naturalAdditiveEndEquiv (B := B) J hn)).surjective y
  have he : (naturalAdditiveEndEquiv (B := B) J hn) (naturalAdditiveFamilyMul J P R) = (naturalAdditiveEndEquiv (B := B) J hn) P * (naturalAdditiveEndEquiv (B := B) J hn) R := rfl
  rw [← he, levelEndAct_e, levelEndAct_e, levelEndAct_e, levelFamilyArrow_mul]

theorem levelEndAct_add (x y : ↥(naturalAdditiveEndSubring (B := B) J hn)) :
    letI : GrpObj (MerelTower.Relative.changeBase B X) := ((levelNativeGroup B J hn)).grp
    (levelEndAct B J hn (x+y)).hom.hom.hom =
      (levelEndAct B J hn x).hom.hom.hom * (levelEndAct B J hn y).hom.hom.hom := by
  obtain ⟨P, rfl⟩ := ((naturalAdditiveEndEquiv (B := B) J hn)).surjective x
  obtain ⟨R, rfl⟩ := ((naturalAdditiveEndEquiv (B := B) J hn)).surjective y
  have he : (naturalAdditiveEndEquiv (B := B) J hn) (naturalAdditiveFamilyAdd J hn P R) = (naturalAdditiveEndEquiv (B := B) J hn) P + (naturalAdditiveEndEquiv (B := B) J hn) R := rfl
  rw [← he, levelEndAct_e, levelEndAct_e, levelEndAct_e]
  exact levelFamilyArrow_add B J hn P R

end
end DotTwoMerel

end Src_DotTwoLevelNativeAction

section Src_DotTwoModelDimensionIso

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open NeronModelInfra GoodReductionJacobian
namespace DotTwoMerel
universe u

theorem model_special_fibre_dimension_of_generic_iso
    {R Q K k : Type u} [CommRing R] [IsLocalRing R]
    [Field Q] [Field K] [Field k]
    {X A : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    {q : A ⟶ Spec (CommRingCat.of Q)} [Smooth f] [Smooth q]
    (G : RelativeGroupLaw R f) (Gq : RelativeGroupLaw Q q)
    (j : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of Q))
    (r : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (e : pullback f j ≅ pullback q b) (g : ℕ)
    (hg : topologicalKrullDim A = g) :
    topologicalKrullDim ↥(pullback f r : Scheme.{u}) = g := by
  obtain ⟨d, hd⟩ := model_field_baseChange_dimensions G
  obtain ⟨dq, hdq⟩ := model_field_baseChange_dimensions Gq
  let e₀ : pullback q (𝟙 _) ≅ A := asIso (pullback.fst q (𝟙 _))
  have hA : topologicalKrullDim A = dq :=
    (IsHomeomorph.topologicalKrullDim_eq _ e₀.hom.homeomorph.isHomeomorph).symm.trans
      (hdq Q (𝟙 _))
  calc
    _ = (d : WithBot ℕ∞) := hd k r
    _ = topologicalKrullDim ↥(pullback f j : Scheme.{u}) := (hd K j).symm
    _ = topologicalKrullDim ↥(pullback q b : Scheme.{u}) :=
      IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph
    _ = (dq : WithBot ℕ∞) := hdq K b
    _ = (g : WithBot ℕ∞) := hA.symm.trans hg
end DotTwoMerel

end Src_DotTwoModelDimensionIso

section Src_DotTwoNeronPort061

noncomputable section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

def tensorPow (L : X.Modules) : ℕ → X.Modules
  | 0 => 𝟙_ X.Modules
  | n + 1 => tensorPow L n ⊗ L

@[simp] theorem tensorPow_zero (L : X.Modules) : L.tensorPow 0 = 𝟙_ X.Modules := rfl

@[simp] theorem tensorPow_succ (L : X.Modules) (n : ℕ) : L.tensorPow (n + 1) = L.tensorPow n ⊗ L :=
    rfl

def tensorPowOneIso (L : X.Modules) : L.tensorPow 1 ≅ L := λ_ L

theorem toSkeleton_tensorPow (L : X.Modules) (n : ℕ) :
    toSkeleton (L.tensorPow n) = toSkeleton L ^ n := by
  induction n with
  | zero => rw [tensorPow_zero, ← Skeleton.one_eq, pow_zero]
  | succ n ih => rw [tensorPow_succ, Skeleton.toSkeleton_tensorObj, ih, pow_succ]

end AlgebraicGeometry.Scheme.Modules

end

end Src_DotTwoNeronPort061

section Src_DotTwoNeronPort156

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_forall_exists_basis_map_eq_of_forall_isAffineOpen

universe u

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace

export AlgebraicGeometry (Scheme IsAffineOpen Scheme.Modules)
namespace AlgebraicGeometry


namespace Scheme

export Scheme (mk Γ isBasis_affineOpens Modules Opens Modules.map_smul)

namespace Modules

export Scheme.Modules (presheaf isSheaf)

namespace RGlue

open Scheme.Modules
open Scheme

variable {X : Scheme.{u}} (M : X.Modules)

theorem res_res {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (x : Γ(M, U)) :
    M.presheaf.map (homOfLE h₂).op (M.presheaf.map (homOfLE h₁).op x) =
      M.presheaf.map (homOfLE (h₂.trans h₁)).op x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem res_res' {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (x : Γ(X, U)) :
    X.presheaf.map (homOfLE h₂).op (X.presheaf.map (homOfLE h₁).op x) =
      X.presheaf.map (homOfLE (h₂.trans h₁)).op x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem res_sum_smul {U W : X.Opens} (h : W ≤ U) {d : ℕ} (c : Fin d → Γ(X, U)) (v : Fin d → Γ(M,
  U)) :
    M.presheaf.map (homOfLE h).op (∑ i, c i • v i) =
      ∑ i, X.presheaf.map (homOfLE h).op (c i) • M.presheaf.map (homOfLE h).op (v i) := by
  rw [map_sum]
  simp only [Modules.map_smul]

variable {V : X.Opens} {d : ℕ} (e : Fin d → Γ(M, V))
  (he : ∀ (W : X.Opens) (hW : W ≤ V), IsAffineOpen W →
    ∃ b : Module.Basis (Fin d) Γ(X, W) Γ(M, W), ∀ i, b i = M.presheaf.map (homOfLE hW).op (e i))

abbrev ι (W : X.Opens) : Type u := { W' : X.Opens // W' ≤ W ∧ IsAffineOpen W' }

theorem cover (W : X.Opens) : W ≤ ⨆ i : ι W, i.1 := by
  intro x hx
  obtain ⟨_, ⟨W', hW', rfl⟩, hxW', hle⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx
    W.isOpen
  exact Opens.mem_iSup.mpr ⟨⟨W', hle, hW'⟩, hxW'⟩
include he in
private theorem linearIndependent (W : X.Opens) (hW : W ≤ V) :
    ∀ c : Fin d → Γ(X, W), ∑ i, c i • M.presheaf.map (homOfLE hW).op (e i) = 0 → c = 0 := by
  intro c hc
  funext i
  refine X.sheaf.eq_of_locally_eq' (fun j : ι W => j.1) W (fun j => homOfLE j.2.1) (cover W) (c i)
    0 ?_
  intro j
  rw [map_zero]
  obtain ⟨b, hb⟩ := he j.1 (j.2.1.trans hW) j.2.2
  have hc' := congrArg (M.presheaf.map (homOfLE j.2.1).op) hc
  rw [res_sum_smul, map_zero] at hc'
  simp only [res_res] at hc'
  have hli := b.linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  have := hli (fun i => X.presheaf.map (homOfLE j.2.1).op (c i)) (by
    simpa only [hb] using hc')
  exact this i
include he in
theorem exists_coords (W : X.Opens) (hW : W ≤ V) (s : Γ(M, W)) :
    ∃ c : Fin d → Γ(X, W), ∑ i, c i • M.presheaf.map (homOfLE hW).op (e i) = s := by
  have hloc : ∀ j : ι W, ∃ c : Fin d → Γ(X, j.1),
      ∑ i, c i • M.presheaf.map (homOfLE (j.2.1.trans hW)).op (e i) = M.presheaf.map (homOfLE
        j.2.1).op s := by
    intro j
    obtain ⟨b, hb⟩ := he j.1 (j.2.1.trans hW) j.2.2
    refine ⟨fun i => b.repr (M.presheaf.map (homOfLE j.2.1).op s) i, ?_⟩
    conv_rhs => rw [← b.sum_repr (M.presheaf.map (homOfLE j.2.1).op s)]
    simp only [hb]
  choose c hc using hloc
  have hcompat : ∀ i, TopCat.Presheaf.IsCompatible X.presheaf (fun j : ι W => j.1) (fun j => c j i)
    := by
    intro i j k
    have key := linearIndependent M e he (j.1 ⊓ k.1) ((inf_le_left.trans j.2.1).trans hW)
      (fun i => X.presheaf.map (Opens.infLELeft j.1 k.1).op (c j i) - X.presheaf.map
        (Opens.infLERight j.1 k.1).op (c k i)) ?_
    · have := congrFun key i
      exact sub_eq_zero.mp this
    · simp only [sub_smul, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      have hj := congrArg (M.presheaf.map (Opens.infLELeft j.1 k.1).op) (hc j)
      have hk := congrArg (M.presheaf.map (Opens.infLERight j.1 k.1).op) (hc k)
      rw [show (Opens.infLELeft j.1 k.1 : j.1 ⊓ k.1 ⟶ j.1) = homOfLE inf_le_left from rfl] at hj ⊢
      rw [show (Opens.infLERight j.1 k.1 : j.1 ⊓ k.1 ⟶ k.1) = homOfLE inf_le_right from rfl] at hk ⊢
      rw [res_sum_smul, res_res] at hj hk
      simp only [res_res] at hj hk
      rw [hj, hk]
  have hglue : ∀ i, ∃ ci : Γ(X, W), ∀ j : ι W, X.presheaf.map (homOfLE j.2.1).op ci = c j i := fun
    i =>
    (X.sheaf.existsUnique_gluing' (fun j : ι W => j.1) W (fun j => homOfLE j.2.1) (cover W)
      (fun j => c j i) (hcompat i)).exists
  choose cg hcg using hglue
  refine ⟨cg, ?_⟩
  refine TopCat.Sheaf.eq_of_locally_eq' (C := Ab) ⟨M.presheaf, M.isSheaf⟩ (fun j : ι W => j.1) W
    (fun j => homOfLE j.2.1) (cover W) _ _ ?_
  intro j
  change M.presheaf.map (homOfLE j.2.1).op _ = M.presheaf.map (homOfLE j.2.1).op s
  rw [res_sum_smul]
  simp only [res_res, hcg]
  exact hc j
include he in
theorem main (W : X.Opens) (hW : W ≤ V) :
    ∃ b : Module.Basis (Fin d) Γ(X, W) Γ(M, W), ∀ i, b i = M.presheaf.map (homOfLE hW).op (e i) :=
      by
  have hli : LinearIndependent Γ(X, W) (fun i => M.presheaf.map (homOfLE hW).op (e i)) :=
    Fintype.linearIndependent_iff.mpr fun g hg i => congrFun (linearIndependent M e he W hW g hg) i
  have hsp : ⊤ ≤ Submodule.span (X.presheaf.obj (op W)) (Set.range fun i => M.presheaf.map (homOfLE
    hW).op (e i)) := by
    intro s _
    obtain ⟨c, hc⟩ := exists_coords M e he W hW s
    rw [← hc]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Module.Basis.mk hli hsp, fun i => Module.Basis.mk_apply hli hsp i⟩

end AlgebraicGeometry.Scheme.Modules.RGlue

end Scheme_Modules_forall_exists_basis_map_eq_of_forall_isAffineOpen
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_forall_exists_basis_map_eq_of_forall_isAffineOpen
universe u
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
theorem AlgebraicGeometry.Scheme.Modules.forall_exists_basis_map_eq_of_forall_isAffineOpen
    {X : Scheme.{u}} (M : X.Modules) {V : X.Opens} {d : ℕ} (e : Fin d → Γ(M, V))
    (he : ∀ (W : X.Opens) (hW : W ≤ V), IsAffineOpen W →
      ∃ b : Module.Basis (Fin d) Γ(X, W) Γ(M, W), ∀ i, b i = M.presheaf.map (homOfLE hW).op (e i)) :
    ∀ (W : X.Opens) (hW : W ≤ V),
      ∃ b : Module.Basis (Fin d) Γ(X, W) Γ(M, W), ∀ i, b i = M.presheaf.map (homOfLE hW).op (e i) :=
  fun W hW => AlgebraicGeometry.Scheme.Modules.RGlue.main M e he W hW
end
end ProofImplementation

end Src_DotTwoNeronPort156

section Src_DotTwoNeronPort160

universe u

open CategoryTheory MonoidalCategory Limits TopologicalSpace

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

instance preservesBinaryProducts_opensMap :
    PreservesLimitsOfShape (Discrete WalkingPair) (Opens.map f.base) where
  preservesLimit {K} := ⟨fun {c} hc => ⟨
    { lift := fun s => homOfLE (by
        have hinf : K.obj ⟨.left⟩ ⊓ K.obj ⟨.right⟩ ≤ c.pt := leOfHom (hc.lift
          { pt := K.obj ⟨.left⟩ ⊓ K.obj ⟨.right⟩
            π := Discrete.natTrans (fun j => match j with
              | ⟨.left⟩ => homOfLE inf_le_left
              | ⟨.right⟩ => homOfLE inf_le_right) })
        have h₁ : s.pt ≤ (Opens.map f.base).obj (K.obj ⟨.left⟩) := leOfHom (s.π.app ⟨.left⟩)
        have h₂ : s.pt ≤ (Opens.map f.base).obj (K.obj ⟨.right⟩) := leOfHom (s.π.app ⟨.right⟩)
        exact (le_inf h₁ h₂).trans (leOfHom ((Opens.map f.base).map (homOfLE hinf))))
      fac := fun s j => Subsingleton.elim _ _
      uniq := fun s m _ => Subsingleton.elim _ _ }⟩⟩

instance preservesTerminal_opensMap :
    PreservesLimitsOfShape (Discrete PEmpty.{1}) (Opens.map f.base) where
  preservesLimit {K} := ⟨fun {c} hc => ⟨
    { lift := fun s => homOfLE (by
        have htop : (⊤ : Y.Opens) ≤ c.pt := leOfHom (hc.lift
          { pt := ⊤, π := Discrete.natTrans (fun j => j.as.elim) })
        exact le_top.trans (leOfHom ((Opens.map f.base).map (homOfLE htop))))
      fac := fun s j => Subsingleton.elim _ _
      uniq := fun s m _ => Subsingleton.elim _ _ }⟩⟩

instance preservesFiniteProducts_opensMap : PreservesFiniteProducts (Opens.map f.base) :=
  Limits.PreservesFiniteProducts.of_preserves_binary_and_terminal _

abbrev pullback₀ : Y.PresheafOfModules ⥤ X.PresheafOfModules :=
  PresheafOfModules.PullbackMonoidal.pb (Opens.map f.base) (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c

instance pullback₀_monoidal : (pullback₀ f).Monoidal :=
  PresheafOfModules.PullbackMonoidal.pullback_monoidal (Opens.map f.base)
    (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c

local instance : (PresheafOfModules.pushforward.{u}
    (F := Opens.map f.base) f.toRingCatSheafHom.hom).IsRightAdjoint :=
  (PresheafOfModules.PullbackMonoidal.adj (Opens.map f.base)
    (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c).isRightAdjoint

variable (Y) in
instance sheafify_isLocalization' : (Modules.sheafify Y).IsLocalization
    (SheafOfModules.presheafW (Opens.grothendieckTopology Y) Y.sheaf.obj) :=
  inferInstanceAs ((SheafOfModules.sheafifyFunctor Y.sheaf.obj
    Y.ringCatSheaf.property).IsLocalization
    (SheafOfModules.presheafW (Opens.grothendieckTopology Y) Y.sheaf.obj))

instance sheafifyPullback_lifting : Localization.Lifting (Modules.sheafify Y)
    (SheafOfModules.presheafW (Opens.grothendieckTopology Y) Y.sheaf.obj)
    (pullback₀ f ⋙ Modules.sheafify X) (Modules.pullback f) :=
  ⟨SheafOfModules.sheafificationCompPullback f.toRingCatSheafHom⟩

instance pullback_monoidal : (Modules.pullback f).Monoidal := by
  have : MorphismProperty.ContainsIdentities (C := Y.PresheafOfModules)
      (SheafOfModules.presheafW (Opens.grothendieckTopology Y) Y.sheaf.obj) :=
    MorphismProperty.ContainsIdentities.inverseImage
      (P := (Opens.grothendieckTopology Y).W (A := AddCommGrpCat.{u}))
      (PresheafOfModules.toPresheaf (Y.sheaf.obj ⋙ forget₂ CommRingCat RingCat))
  letI := SheafOfModules.presheafW_isMonoidal
    (J := Opens.grothendieckTopology Y) Y.sheaf.obj Y.ringCatSheaf.property
  exact Localization.Monoidal.functorMonoidalOfComp (Modules.sheafify Y)
    (SheafOfModules.presheafW (Opens.grothendieckTopology Y) Y.sheaf.obj)
    (Modules.pullback f) (pullback₀ f ⋙ Modules.sheafify X)

def pullbackTensorObjIso (L M : Y.Modules) :
    (Modules.pullback f).obj (L ⊗ M) ≅ (Modules.pullback f).obj L ⊗ (Modules.pullback f).obj M :=
  (Functor.Monoidal.μIso (Modules.pullback f) L M).symm

def pullbackTensorUnitObjIso : (Modules.pullback f).obj (𝟙_ Y.Modules) ≅ 𝟙_ X.Modules :=
  (Functor.Monoidal.εIso (Modules.pullback f)).symm

end AlgebraicGeometry.Scheme.Modules

end

end Src_DotTwoNeronPort160

section Src_DotTwoNeronPort198

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs.isIntegral_of_smooth_of_preconnectedSpace

universe u

open CategoryTheory AlgebraicGeometry

end isIntegral_of_smooth_of_preconnectedSpace
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.isIntegral_of_smooth_of_preconnectedSpace
universe u
open CategoryTheory AlgebraicGeometry
theorem AlgebraicGeometry.isIntegral_of_smooth_of_preconnectedSpace
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [Smooth f] [PreconnectedSpace X] [Nonempty X] : IsIntegral X := by
  have : LocallyOfFiniteType f := inferInstance
  have : IsLocallyNoetherian (Spec (CommRingCat.of k)) := inferInstance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : ConnectedSpace X := { toPreconnectedSpace := inferInstance, toNonempty := inferInstance }
  exact
    AlgebraicGeometry.isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk X
    fun x => by
      have := AlgebraicGeometry.Smooth.isRegularLocalRing_stalk (f := f) x
      exact IsRegularLocalRing.isDomain _
end
end ProofImplementation

end Src_DotTwoNeronPort198

section Src_DotTwoNeronPort210

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory Opposite Limits

variable {R : Type u} [CommRing R] {V : Scheme.{u}}

namespace Scheme.OrderedAffineCover

variable (π : V ⟶ Spec (.of R)) (K : V.OrderedAffineCover)

theorem isAffineOpen_inf_of_isSeparated [IsSeparated π] {U W : V.Opens} (hU : IsAffineOpen U)
    (hW : IsAffineOpen W) : IsAffineOpen (U ⊓ W) := by
  have : IsAffineHom (pullback.diagonal π) := inferInstance
  exact isAffineHom_diagonal_iff.mp this ⊤ (isAffineOpen_top _)
    U (fun _ _ ↦ trivial) W (fun _ _ ↦ trivial) hU hW

theorem isAffineOpen_inter [IsSeparated π] {i : ℕ} (s : K.Idx i) : IsAffineOpen (K.inter s) := by
  suffices h : ∀ (n : ℕ) (t : Fin (n + 1) → K.ι), IsAffineOpen (⨅ j, K.U (t j)) from h i s.1
  intro n
  induction n with
  | zero =>
    intro t
    have h1 : (⨅ j : Fin 1, K.U (t j)) = K.U (t 0) :=
      le_antisymm (iInf_le _ 0) (le_iInf fun j => by fin_cases j; exact le_rfl)
    rw [h1]; exact K.isAffineOpen (t 0)
  | succ m ih =>
    intro t
    have hsplit : (⨅ j : Fin (m + 2), K.U (t j)) = K.U (t 0) ⊓ (⨅ j : Fin (m + 1), K.U (t j.succ))
      :=
      le_antisymm (le_inf (iInf_le _ 0) (le_iInf fun j => iInf_le _ j.succ))
        (le_iInf fun j => Fin.cases inf_le_left (fun k => inf_le_right.trans (iInf_le _ k)) j)
    rw [hsplit]
    exact isAffineOpen_inf_of_isSeparated π (K.isAffineOpen (t 0)) (ih (t ∘ Fin.succ))

abbrev affineInter [IsSeparated π] {i : ℕ} (s : K.Idx i) : V.affineOpens :=
  ⟨K.inter s, K.isAffineOpen_inter π s⟩

end Scheme.OrderedAffineCover

namespace OModulePresheaf

variable {π : V ⟶ Spec (.of R)}

structure Hom (F G : OModulePresheaf π) where

  app : ∀ U : V.Opens, F.obj U →ₗ[R] G.obj U

  app_smul : ∀ (U : V.Opens) (a : Γ(V, U)) (x : F.obj U), app U (a • x) = a • app U x

  naturality : ∀ {U U' : V.Opens} (h : U ≤ U'), app U ∘ₗ F.res h = G.res h ∘ₗ app U'

structure SES (F₁ F₂ F₃ : OModulePresheaf π) where

  inc : Hom F₁ F₂

  proj : Hom F₂ F₃

  injective : ∀ U : V.Opens, Function.Injective (inc.app U)

  surjective : ∀ U : V.Opens, Function.Surjective (proj.app U)

  exact : ∀ U : V.Opens, LinearMap.range (inc.app U) = LinearMap.ker (proj.app U)

structure AffHom (F G : OModulePresheaf π) where

  app : ∀ U : V.affineOpens, F.obj U.1 →ₗ[R] G.obj U.1

  app_smul : ∀ (U : V.affineOpens) (a : Γ(V, U.1)) (x : F.obj U.1), app U (a • x) = a • app U x

  naturality : ∀ {U U' : V.affineOpens} (h : U.1 ≤ U'.1), app U ∘ₗ F.res h = G.res h ∘ₗ app U'

structure AffSES (F₁ F₂ F₃ : OModulePresheaf π) where

  inc : AffHom F₁ F₂

  proj : AffHom F₂ F₃

  injective : ∀ U : V.affineOpens, Function.Injective (inc.app U)

  surjective : ∀ U : V.affineOpens, Function.Surjective (proj.app U)

  exact : ∀ U : V.affineOpens, LinearMap.range (inc.app U) = LinearMap.ker (proj.app U)

namespace Hom

variable {F G H : OModulePresheaf π}

def appSections (φ : Hom F G) (U : V.Opens) : F.obj U →ₗ[Γ(V, U)] G.obj U :=
  { toFun := φ.app U, map_add' := (φ.app U).map_add, map_smul' := φ.app_smul U }

@[simp] theorem appSections_apply (φ : Hom F G) (U : V.Opens) (x : F.obj U) :
    φ.appSections U x = φ.app U x := rfl

theorem naturality_apply (φ : Hom F G) {U U' : V.Opens} (h : U ≤ U') (x : F.obj U') :
    φ.app U (F.res h x) = G.res h (φ.app U' x) :=
  congrFun (congrArg DFunLike.coe (φ.naturality h)) x

variable (F) in

protected def id : Hom F F where
  app _ := LinearMap.id
  app_smul _ _ _ := rfl
  naturality _ := rfl

def comp (ψ : Hom G H) (φ : Hom F G) : Hom F H where
  app U := ψ.app U ∘ₗ φ.app U
  app_smul U a x := by
    change ψ.app U (φ.app U (a • x)) = a • ψ.app U (φ.app U x)
    rw [φ.app_smul, ψ.app_smul]
  naturality h := by
    rw [LinearMap.comp_assoc, φ.naturality, ← LinearMap.comp_assoc, ψ.naturality,
      LinearMap.comp_assoc]

@[simp] theorem id_app (U : V.Opens) (x : F.obj U) : (Hom.id F).app U x = x := rfl
@[simp] theorem comp_app (ψ : Hom G H) (φ : Hom F G) (U : V.Opens) (x : F.obj U) :
    (ψ.comp φ).app U x = ψ.app U (φ.app U x) := rfl

def toAffHom (φ : Hom F G) : AffHom F G where
  app U := φ.app U.1
  app_smul U := φ.app_smul U.1
  naturality h := φ.naturality h

@[simp] theorem toAffHom_app (φ : Hom F G) (U : V.affineOpens) : φ.toAffHom.app U = φ.app U.1 := rfl

end Hom

namespace AffHom

variable {F G H : OModulePresheaf π}

def appSections (φ : AffHom F G) (U : V.affineOpens) : F.obj U.1 →ₗ[Γ(V, U.1)] G.obj U.1 :=
  { toFun := φ.app U, map_add' := (φ.app U).map_add, map_smul' := φ.app_smul U }

@[simp] theorem appSections_apply (φ : AffHom F G) (U : V.affineOpens) (x : F.obj U.1) :
    φ.appSections U x = φ.app U x := rfl

theorem naturality_apply (φ : AffHom F G) {U U' : V.affineOpens} (h : U.1 ≤ U'.1) (x : F.obj U'.1) :
    φ.app U (F.res h x) = G.res h (φ.app U' x) :=
  congrFun (congrArg DFunLike.coe (φ.naturality h)) x

variable (F) in

protected def id : AffHom F F where
  app _ := LinearMap.id
  app_smul _ _ _ := rfl
  naturality _ := rfl

def comp (ψ : AffHom G H) (φ : AffHom F G) : AffHom F H where
  app U := ψ.app U ∘ₗ φ.app U
  app_smul U a x := by
    change ψ.app U (φ.app U (a • x)) = a • ψ.app U (φ.app U x)
    rw [φ.app_smul, ψ.app_smul]
  naturality h := by
    rw [LinearMap.comp_assoc, φ.naturality, ← LinearMap.comp_assoc, ψ.naturality,
      LinearMap.comp_assoc]

@[simp] theorem id_app (U : V.affineOpens) (x : F.obj U.1) : (AffHom.id F).app U x = x := rfl
@[simp] theorem comp_app (ψ : AffHom G H) (φ : AffHom F G) (U : V.affineOpens) (x : F.obj U.1) :
    (ψ.comp φ).app U x = ψ.app U (φ.app U x) := rfl

end AffHom

def SES.toAffSES {F₁ F₂ F₃ : OModulePresheaf π} (S : SES F₁ F₂ F₃) : AffSES F₁ F₂ F₃ where
  inc := S.inc.toAffHom
  proj := S.proj.toAffHom
  injective U := S.injective U.1
  surjective U := S.surjective U.1
  exact U := S.exact U.1

section Cochains

variable [IsSeparated π] (K : V.OrderedAffineCover) {F G : OModulePresheaf π}

def AffHom.cochainMap (φ : AffHom F G) (i : ℕ) : F.cochain K i →ₗ[R] G.cochain K i :=
  LinearMap.pi fun s => (φ.app (K.affineInter π s)).comp (LinearMap.proj s)

theorem AffHom.cochainMap_apply (φ : AffHom F G) (i : ℕ) (f : F.cochain K i) (s : K.Idx i) :
    φ.cochainMap K i f s = φ.app (K.affineInter π s) (f s) := rfl

theorem AffHom.cochainMap_comp_d (φ : AffHom F G) (i : ℕ) :
    φ.cochainMap K (i + 1) ∘ₗ F.d K i = G.d K i ∘ₗ φ.cochainMap K i := by
  refine LinearMap.ext fun f => funext fun s => ?_
  simp only [LinearMap.comp_apply, AffHom.cochainMap_apply, OModulePresheaf.d_apply, map_sum,
    map_zsmul]
  exact Finset.sum_congr rfl fun j _ => congrArg _
    (φ.naturality_apply (U := K.affineInter π s) (U' := K.affineInter π (K.face s j))
      (K.inter_le_inter_face s j) _)

def AffHom.kerMap (φ : AffHom F G) (i : ℕ) :
    LinearMap.ker (F.d K i) →ₗ[R] LinearMap.ker (G.d K i) :=
  (φ.cochainMap K i).restrict fun f hf => LinearMap.mem_ker.mpr <| by
    rw [← LinearMap.comp_apply, ← AffHom.cochainMap_comp_d, LinearMap.comp_apply,
      LinearMap.mem_ker.mp hf, map_zero]

@[simp] theorem AffHom.kerMap_coe (φ : AffHom F G) (i : ℕ) (x : LinearMap.ker (F.d K i)) :
    (φ.kerMap K i x : G.cochain K i) = φ.cochainMap K i x := rfl

abbrev AffHom.H0Map (φ : AffHom F G) : F.H0 K →ₗ[R] G.H0 K := φ.kerMap K 0

def AffHom.HSuccMap (φ : AffHom F G) (i : ℕ) : F.HSucc K i →ₗ[R] G.HSucc K i :=
  Submodule.mapQ _ _ (φ.kerMap K (i + 1)) fun x hx => by
    obtain ⟨g, hg⟩ := (Submodule.mem_comap.mp hx)
    refine Submodule.mem_comap.mpr ⟨φ.cochainMap K i g, ?_⟩
    change G.d K i _ = φ.cochainMap K (i + 1) x.1
    rw [← LinearMap.comp_apply, ← AffHom.cochainMap_comp_d, LinearMap.comp_apply, hg]
    rfl

theorem AffHom.HSuccMap_mk (φ : AffHom F G) (i : ℕ) (x : LinearMap.ker (F.d K (i + 1))) :
    φ.HSuccMap K i (Submodule.Quotient.mk x) = Submodule.Quotient.mk (φ.kerMap K (i + 1) x) := rfl

end Cochains

end OModulePresheaf

end AlgebraicGeometry

end

end Src_DotTwoNeronPort210

section Src_DotTwoNeronPort219

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_d_comp_d

open AlgebraicGeometry
open CategoryTheory

namespace AlgebraicGeometry
namespace OModulePresheaf
open OModulePresheaf
namespace DCompD

universe u

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
variable (F : OModulePresheaf π) (K : V.OrderedAffineCover)

theorem res_at_eq {i : ℕ} {t t' : K.Idx i} (heq : t = t') (f : F.cochain K i) {U : V.Opens}
    (h : U ≤ K.inter t) (h' : U ≤ K.inter t') : F.res h (f t) = F.res h' (f t') := by
  subst heq; rfl

theorem d_comp_d (i : ℕ) : F.d K (i + 1) ∘ₗ F.d K i = 0 := by
  refine LinearMap.ext fun f => funext fun s => ?_
  rw [LinearMap.comp_apply, F.d_apply, LinearMap.zero_apply, Pi.zero_apply]
  simp only [F.d_apply, map_sum, map_zsmul, Finset.smul_sum, smul_smul, ← pow_add]
  have hres : ∀ (a : Fin (i + 3)) (b : Fin (i + 2)),
      F.res (K.inter_le_inter_face s a)
          (F.res (K.inter_le_inter_face (K.face s a) b) (f (K.face (K.face s a) b)))
        = F.res ((K.inter_le_inter_face s a).trans (K.inter_le_inter_face (K.face s a) b))
            (f (K.face (K.face s a) b)) :=
    fun a b => (congrFun (congrArg DFunLike.coe (F.res_comp _ _)) _).symm
  simp only [hres]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  set S : Finset (Fin (i + 3) × Fin (i + 2)) := {ab | (ab.1 : ℕ) ≤ (ab.2 : ℕ)}
  rw [← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij
    (fun ab (hab : ab ∈ S) =>
      (ab.2.succ, Fin.castLT ab.1 (Nat.lt_of_le_of_lt (Finset.mem_filter.mp hab).2 ab.2.isLt)))
    ?hmem ?hinj ?hsurj ?hterm
  case hmem =>
    rintro ⟨a, b⟩ hab
    simp only [S, Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_succ, not_le, Fin.val_castLT]
    exact Nat.lt_succ_of_le (Finset.mem_filter.mp hab).2
  case hinj =>
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
    have h2 := congrArg Prod.snd heq
    exact Prod.ext (Fin.eq_of_val_eq (by simpa using congrArg Fin.val h2))
      (Fin.succ_injective _ (congrArg Prod.fst heq))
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
    have hface : K.face (K.face s a) b = K.face (K.face s b.succ) a' := by
      apply Subtype.ext
      change s.1 ∘ (Fin.succAbove a ∘ Fin.succAbove b) = s.1 ∘ (Fin.succAbove b.succ ∘
        Fin.succAbove a')
      rw [← hacs, Fin.succAbove_comp_succAbove_of_le halt]
    have hsign : ((-1 : ℤ) ^ ((a : ℕ) + (b : ℕ)))
        = -((-1 : ℤ) ^ (((b.succ : Fin (i + 3)) : ℕ) + (a' : ℕ))) := by
      simp only [Fin.val_succ, a', Fin.val_castLT]
      rw [show ((b : ℕ) + 1 + (a : ℕ)) = ((a : ℕ) + (b : ℕ)) + 1 from by ring, pow_succ]; ring
    rw [hsign, neg_smul]
    refine congrArg Neg.neg (congrArg₂ (· • ·) (by congr 1) ?_)
    exact res_at_eq F K hface f _ _

end AlgebraicGeometry.OModulePresheaf.DCompD

universe u
end OModulePresheaf_d_comp_d
end Proofs
end Sheaves
end Cohomology
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Sheaves AlgebraicCurves.Cohomology.Sheaves.Proofs AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_d_comp_d
open AlgebraicGeometry
open CategoryTheory
universe u
open AlgebraicCurves.Cohomology.Sheaves.Proofs in
open AlgebraicGeometry OModulePresheaf_d_comp_d.AlgebraicGeometry in
theorem AlgebraicGeometry.OModulePresheaf.d_comp_d {R : Type u} [CommRing R] {V :
    Scheme.{u}} {π : V ⟶ Spec (.of R)}
    (F : OModulePresheaf π) (K : V.OrderedAffineCover) (i : ℕ) :
    F.d K (i + 1) ∘ₗ F.d K i = 0 :=
  OModulePresheaf.DCompD.d_comp_d F K i
theorem AlgebraicGeometry.OModulePresheaf.d_comp_d_apply
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
    (F : OModulePresheaf π) (K : V.OrderedAffineCover) (i : ℕ) (c : F.cochain K i) :
    F.d K (i + 1) (F.d K i c) = 0 := by
  have h := LinearMap.congr_fun (F.d_comp_d K i) c
  rwa [LinearMap.comp_apply, LinearMap.zero_apply] at h
end
end ProofImplementation

end Src_DotTwoNeronPort219

section Src_DotTwoNeronPort233

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_iff_of_cochain_equiv

universe u

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite

noncomputable section

namespace AlgebraicGeometry
namespace OModulePresheaf
open OModulePresheaf

section CochainEquiv

variable {R : Type u} [CommRing R] {V V' : Scheme.{u}} {π : V ⟶ Spec (.of R)} {π' : V' ⟶ Spec (.of
  R)}
variable (F : OModulePresheaf π) (G : OModulePresheaf π') (K : V.OrderedAffineCover) (K' :
  V'.OrderedAffineCover)
variable (e : ∀ q, F.cochain K q ≃ₗ[R] G.cochain K' q)
variable (he : ∀ q x, e (q + 1) (F.d K q x) = G.d K' q (e q x))

include he in
theorem d_comp_equiv (q : ℕ) :
    G.d K' q ∘ₗ (e q : F.cochain K q →ₗ[R] G.cochain K' q) = (e (q + 1) : _ →ₗ[R] _) ∘ₗ F.d K q :=
  LinearMap.ext fun x => (he q x).symm

include he in
theorem map_ker_d (q : ℕ) :
    Submodule.map (e q : F.cochain K q →ₗ[R] G.cochain K' q) (LinearMap.ker (F.d K q)) =
      LinearMap.ker (G.d K' q) := by
  rw [Submodule.map_equiv_eq_comap_symm, ← LinearMap.ker_comp, ← LinearEquiv.ker_comp (e (q + 1))]
  congr 1
  refine LinearMap.ext fun y => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [he, LinearEquiv.apply_symm_apply]

def kerEquiv (q : ℕ) : LinearMap.ker (F.d K q) ≃ₗ[R] LinearMap.ker (G.d K' q) :=
  LinearEquiv.ofSubmodules (e q) _ _ (map_ker_d F G K K' e he q)

theorem kerEquiv_apply_coe (q : ℕ) (x : LinearMap.ker (F.d K q)) :
    (kerEquiv F G K K' e he q x).1 = e q x.1 := rfl

include he in
theorem map_comap_range (q : ℕ) :
    Submodule.map (kerEquiv F G K K' e he (q + 1) : _ →ₗ[R] _)
        ((LinearMap.range (F.d K q)).comap (LinearMap.ker (F.d K (q + 1))).subtype)
      = (LinearMap.range (G.d K' q)).comap (LinearMap.ker (G.d K' (q + 1))).subtype := by
  ext y
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
  constructor
  · rintro ⟨x, ⟨z, hz⟩, rfl⟩
    exact ⟨e q z, by change G.d K' q (e q z) = e (q + 1) x.1; rw [← he, hz]⟩
  · rintro ⟨z, hz⟩
    refine ⟨(kerEquiv F G K K' e he (q + 1)).symm y, ⟨(e q).symm z, ?_⟩,
      LinearEquiv.apply_symm_apply _ _⟩
    apply (e (q + 1)).injective
    rw [he, LinearEquiv.apply_symm_apply, hz]
    exact (congrArg Subtype.val ((kerEquiv F G K K' e he (q + 1)).apply_symm_apply y)).symm

def hSuccEquiv (q : ℕ) : F.HSucc K q ≃ₗ[R] G.HSucc K' q :=
  Submodule.Quotient.equiv _ _ (kerEquiv F G K K' e he (q + 1)) (map_comap_range F G K K' e he q)

include he in
theorem cechFinite_iff_of_cochainEquiv : F.CechFinite K ↔ G.CechFinite K' := by
  rw [OModulePresheaf.cechFinite_iff, OModulePresheaf.cechFinite_iff]
  refine ⟨fun ⟨h0, h⟩ => ⟨?_, fun q => ?_⟩, fun ⟨h0, h⟩ => ⟨?_, fun q => ?_⟩⟩
  · have := h0; exact Module.Finite.equiv (kerEquiv F G K K' e he 0)
  · have := h q; exact Module.Finite.equiv (hSuccEquiv F G K K' e he q)
  · have := h0; exact Module.Finite.equiv (kerEquiv F G K K' e he 0).symm
  · have := h q; exact Module.Finite.equiv (hSuccEquiv F G K K' e he q).symm

end CochainEquiv

end AlgebraicGeometry.OModulePresheaf

end

end OModulePresheaf_cechFinite_iff_of_cochain_equiv
end Proofs
end Cech
end Cohomology
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Cech AlgebraicCurves.Cohomology.Cech.Proofs AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_iff_of_cochain_equiv
universe u
open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite
theorem AlgebraicGeometry.OModulePresheaf.cechFinite_iff_of_cochain_equiv
    {R : Type u} [CommRing R] {V V' : Scheme.{u}} {π : V ⟶ Spec (.of R)} {π' : V' ⟶ Spec (.of R)}
    (F : OModulePresheaf π) (G : OModulePresheaf π') (K : V.OrderedAffineCover) (K' :
      V'.OrderedAffineCover)
    (e : ∀ q, F.cochain K q ≃ₗ[R] G.cochain K' q) (he : ∀ q x, e (q + 1) (F.d K q x) = G.d K' q (e
      q x)) :
    F.CechFinite K ↔ G.CechFinite K' :=
  AlgebraicGeometry.OModulePresheaf.cechFinite_iff_of_cochainEquiv F G K K' e he
end
end ProofImplementation

end Src_DotTwoNeronPort233

section Src_DotTwoNeronPort239

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial

namespace AlgebraicGeometry

private noncomputable local instance gradedAlgebraNeronPort239L1 {σ : Type*} {R : Type*} [CommSemiring R] :

    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

namespace ProjSpace

section StdCover

variable (R : Type u) [CommRing R] (n : ℕ)


def stdCover : Scheme.OrderedAffineCover.{u} (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) where
  ι := ULift.{u} (Fin (n + 1))
  U j := AlgebraicGeometry.Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j.down)
  isAffineOpen j := AlgebraicGeometry.Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j.down)
    ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X R j.down))
    one_pos
  iSup_eq_top := by
    have key : (⨆ j : ULift.{u} (Fin (n + 1)),
        AlgebraicGeometry.Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j.down))
        = ⨆ j : Fin (n + 1), AlgebraicGeometry.Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j) := by
      refine le_antisymm (iSup_le fun j => ?_) (iSup_le fun j => ?_)
      · exact le_iSup (fun j' : Fin (n + 1) => AlgebraicGeometry.Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X j')) j.down
      · exact le_iSup (fun j' : ULift.{u} (Fin (n + 1)) =>
          AlgebraicGeometry.Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X j'.down)) (ULift.up j)
    rw [key]
    exact AlgebraicGeometry.Proj.iSup_basicOpen_eq_top (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) _
      (irrelevant_le_span_X R n)

theorem stdCover_U (j : ULift.{u} (Fin (n + 1))) :
    (stdCover R n).U j = AlgebraicGeometry.Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j.down) := rfl

end StdCover

section StdCoverPullback

variable {A : Type u} [CommRing A] {n : ℕ}
variable {W : Scheme.{u}}
  (ι : W ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsAffineHom ι]

def stdCoverPullback : Scheme.OrderedAffineCover.{u} W :=
  let f := ι
  { ι := ULift.{u} (Fin (n + 1))
    U := fun j => f ⁻¹ᵁ ((stdCover A n).U j)
    isAffineOpen := fun j => ((stdCover A n).isAffineOpen j).preimage f
    iSup_eq_top := Scheme.Hom.iSup_preimage_eq_top f (stdCover A n).iSup_eq_top }

theorem stdCoverPullback_U (j : ULift.{u} (Fin (n + 1))) :
    (stdCoverPullback ι).U j = ι ⁻¹ᵁ (stdCover A n).U j := rfl

end StdCoverPullback

end ProjSpace

end AlgebraicGeometry

end

end Src_DotTwoNeronPort239

section Src_DotTwoNeronPort251

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_finite_cohomology_FD

universe u

noncomputable section

open Finset Function MvPolynomial

end
end ProjSpaceCech_GradedModule_finite_cohomology_FD
end Proofs
end Cech
end Cohomology
end AlgebraicCurves
noncomputable section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Cech AlgebraicCurves.Cohomology.Cech.Proofs AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_finite_cohomology_FD
universe u
open Finset Function MvPolynomial
theorem ProjSpaceCech.GradedModule.finite_cohomology_FD (R : Type u) [CommRing R] (n : ℕ)
    (d₀ : ℤ) (i : ℕ) :
    Module.Finite R (ProjSpaceCech.GradedModule.H (ProjSpaceCech.GradedModule.FD R n d₀) i) :=
  by
  obtain ⟨e⟩ := ProjSpaceCech.GradedModule.nonempty_HEquiv_FD R n d₀ i
  have := ProjSpaceCech.Twist.finite_cohomology R n d₀ i
  exact Module.Finite.equiv e
end
end ProofImplementation

end Src_DotTwoNeronPort251

section Src_DotTwoNeronPort291

section ProofImplementation

namespace AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
namespace abelianSchemePropertyBundle_fibreStr

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

end abelianSchemePropertyBundle_fibreStr
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.AbelianSchemes AlgebraicCurves.Geometry.AbelianSchemes.Theorems AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs.abelianSchemePropertyBundle_fibreStr
open CategoryTheory hiding IsConnected
open CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
universe u
theorem GoodReductionJacobian.abelianSchemePropertyBundle_fibreStr
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (hA : AbelianSchemePropertyBundle R f) (s : (Spec (CommRingCat.of R) : Scheme.{u})) :
    AbelianSchemePropertyBundle (RelativeGroupLaw.baseResidueField s) (RelativeGroupLaw.fibreStr f
      s) := by
  have : Smooth f := hA.smooth
  have : IsProper f := hA.proper
  refine ⟨inferInstance, inferInstance, ?_, ⟨(Classical.choice hA.hasGroupLaw).fibre s⟩⟩
  intro s'
  have huniv : (RelativeGroupLaw.fibreStr f s).base ⁻¹' {s'} = Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  rw [huniv]
  have hconn : IsConnected (f.base ⁻¹' {s}) := hA.connectedFibres s
  have : ConnectedSpace (f.base ⁻¹' {s}) := isConnected_iff_connectedSpace.mp hconn
  have h1 : IsConnected (Set.univ : Set (f.fiber s)) := by
    have h := (isConnected_univ (α := f.base ⁻¹' {s})).image _ (f.fiberHomeo
      s).symm.continuous.continuousOn
    rwa [Set.image_univ_of_surjective (f.fiberHomeo s).symm.surjective] at h
  exact h1
end
end ProofImplementation

end Src_DotTwoNeronPort291

section Src_DotTwoNeronPort293

section ProofImplementation

namespace AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
namespace AbelianSchemePropertyBundle_geometricallyIntegral

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace S17A0

theorem isIntegral_of_smooth_of_connectedSpace {K : Type u} [Field K] {X : Scheme.{u}}
    (t : X ⟶ Spec (CommRingCat.of K)) [Smooth t] [ConnectedSpace X] : IsIntegral X := by
  have : LocallyOfFiniteType t := inferInstance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian t
  exact
    AlgebraicGeometry.isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk
    X fun x => by
      have := AlgebraicGeometry.Smooth.isRegularLocalRing_stalk (f := t) x
      exact IsRegularLocalRing.isDomain _

scoped instance subsingleton_spec_field (K : Type u) [Field K] :
    Subsingleton ↥(Spec (CommRingCat.of K)) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum K))

scoped instance nonempty_spec_field (K : Type u) [Field K] :
    Nonempty ↥(Spec (CommRingCat.of K)) :=
  inferInstanceAs (Nonempty (PrimeSpectrum K))

section Stacks04KV

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of k))
  (e : Spec (CommRingCat.of k) ⟶ A) (he : e ≫ f = 𝟙 _)

noncomputable abbrev bc (k K : Type u) [Field k] [Field K] [Algebra k K] :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

noncomputable def pt' : Spec (CommRingCat.of K) ⟶ pullback f (bc k K) :=
  pullback.lift (bc k K ≫ e) (𝟙 _) (by rw [Category.assoc, he, Category.comp_id, Category.id_comp])

@[local simp] theorem pt'_fst : pt' f e he ≫ pullback.fst f (bc k K) = bc k K ≫ e :=
  pullback.lift_fst _ _ _
include he in
theorem subsingleton_pullback_section :
    Subsingleton ↥(pullback e (pullback.fst f (bc k K))) := by
  let i₁ : pullback e (pullback.fst f (bc k K)) ≅ pullback (e ≫ f) (bc k K) :=
    pullbackRightPullbackFstIso f (bc k K) e
  let i₂ : pullback (e ≫ f) (bc k K) ≅ pullback (𝟙 _) (bc k K) := pullback.congrHom he rfl
  have : IsIso (pullback.snd (𝟙 (Spec (CommRingCat.of k))) (bc k K)) := inferInstance
  let j : pullback e (pullback.fst f (bc k K)) ⟶ Spec (CommRingCat.of K) :=
    i₁.hom ≫ i₂.hom ≫ pullback.snd (𝟙 _) (bc k K)
  have : IsIso j := by unfold j; infer_instance
  exact (Scheme.Hom.homeomorph j).subsingleton

theorem eq_pt'_of_fst_eq (v : ↥(pullback f (bc k K)))
    (hv : pullback.fst f (bc k K) v = e (IsLocalRing.closedPoint k)) :
    v = pt' f e he (IsLocalRing.closedPoint K) := by
  have hrange : Set.range (pullback.snd e (pullback.fst f (bc k K))) =
      pullback.fst f (bc k K) ⁻¹' Set.range e := Scheme.Pullback.range_snd _ _
  have hv' : v ∈ Set.range (pullback.snd e (pullback.fst f (bc k K))) := by
    rw [hrange]; exact ⟨_, hv.symm⟩
  have hp' : pt' f e he (IsLocalRing.closedPoint K) ∈
      Set.range (pullback.snd e (pullback.fst f (bc k K))) := by
    rw [hrange]
    refine ⟨(bc k K) (IsLocalRing.closedPoint K), ?_⟩
    exact (congrArg
      (fun φ : Spec (CommRingCat.of K) ⟶ A => φ (IsLocalRing.closedPoint K))
      (pt'_fst f e he (K := K))).symm
  obtain ⟨z, rfl⟩ := hv'
  obtain ⟨z', hz'⟩ := hp'
  have := subsingleton_pullback_section f e he (K := K)
  rw [← hz', Subsingleton.elim z z']
include he in
theorem connectedSpace_pullback [Algebra.IsAlgebraic k K] [ConnectedSpace A] :
    ConnectedSpace ↥(pullback f (bc k K)) := by
  have : UniversallyOpen (bc k K) := inferInstance
  have hopen : IsOpenMap (pullback.fst f (bc k K)) := (pullback.fst f (bc k K)).isOpenMap
  have : IsIntegralHom (bc k K) := by
    rw [IsIntegralHom.SpecMap_iff, CommRingCat.hom_ofHom, algebraMap_isIntegral_iff]
    exact Algebra.isAlgebraic_iff_isIntegral.mp inferInstance
  have hbc : MorphismProperty.IsStableUnderBaseChange
      (@UniversallyClosed : MorphismProperty Scheme.{u}) :=
    universallyClosed_isStableUnderBaseChange
  have : UniversallyClosed (pullback.fst f (bc k K)) :=
    hbc.of_isPullback (IsPullback.of_hasPullback f (bc k K)).flip inferInstance
  have hclosed : IsClosedMap (pullback.fst f (bc k K)) := (pullback.fst f (bc k K)).isClosedMap
  obtain ⟨x₁, hx₁def⟩ : ∃ x : ↥(pullback f (bc k K)), x = pt' f e he (IsLocalRing.closedPoint K) :=
    ⟨_, rfl⟩
  have key : ∀ s : Set ↥(pullback f (bc k K)), IsClopen s → x₁ ∈ s → s = Set.univ := by
    intro s hs hxs
    have himg : IsClopen (pullback.fst f (bc k K) '' sᶜ) :=
      ⟨hclosed _ hs.compl.isClosed, hopen _ hs.compl.isOpen⟩
    rcases isClopen_iff.mp himg with h0 | h1
    · exact Set.compl_empty_iff.mp (Set.image_eq_empty.mp h0)
    · exfalso
      have hmem : e (IsLocalRing.closedPoint k) ∈ pullback.fst f (bc k K) '' sᶜ :=
        h1 ▸ Set.mem_univ _
      obtain ⟨v, hvs, hv⟩ := hmem
      have hv' : v = x₁ := hx₁def ▸ eq_pt'_of_fst_eq f e he v hv
      rw [hv'] at hvs
      exact hvs hxs
  rw [connectedSpace_iff_clopen]
  refine ⟨⟨x₁⟩, fun s hs => ?_⟩
  by_cases hxs : x₁ ∈ s
  · exact Or.inr (key s hs hxs)
  · exact Or.inl (Set.compl_univ_iff.mp (key sᶜ hs.compl hxs))

end Stacks04KV

end S17A0

end AbelianSchemePropertyBundle_geometricallyIntegral
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.AbelianSchemes AlgebraicCurves.Geometry.AbelianSchemes.Theorems AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs.AbelianSchemePropertyBundle_geometricallyIntegral
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open S17A0 in
theorem GoodReductionJacobian.AbelianSchemePropertyBundle.geometricallyIntegral
    {k : Type u} [Field k] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)}
    (hA : AbelianSchemePropertyBundle k f) : GeometricallyIntegral f := by
  have : Smooth f := hA.smooth
  obtain ⟨L⟩ := hA.hasGroupLaw
  let e : Spec (CommRingCat.of k) ⟶ A := (L.one (𝟙 _)).1
  have he : e ≫ f = 𝟙 _ := (L.one (𝟙 _)).2
  have : ConnectedSpace ↥A := by
    rw [connectedSpace_iff_univ]
    convert hA.connectedFibres (IsLocalRing.closedPoint k) using 1
    exact (Set.eq_univ_of_forall fun a =>
      Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (Subsingleton.elim _ _))).symm
  let K := AlgebraicClosure k
  have : ConnectedSpace ↥(pullback f (bc k K)) := connectedSpace_pullback f e he
  have hbcSmooth : MorphismProperty.IsStableUnderBaseChange
      (@Smooth : MorphismProperty Scheme.{u}) := smooth_isStableUnderBaseChange
  have : Smooth (pullback.snd f (bc k K)) :=
    hbcSmooth.of_isPullback (IsPullback.of_hasPullback f (bc k K)) hA.smooth
  have : IsIntegral (pullback f (bc k K)) :=
    isIntegral_of_smooth_of_connectedSpace (pullback.snd f (bc k K))
  have : LocallyOfFiniteType (pullback.snd f (bc k K)) := inferInstance
  have : GeometricallyIntegral (pullback.snd f (bc k K)) :=
    AlgebraicGeometry.geometricallyIntegral_of_isAlgClosed _
  have : GeometricallyConnected (pullback.snd f (bc k K)) :=
    AlgebraicGeometry.GeometricallyIrreducible.geometricallyConnected _
  have : MorphismProperty.DescendsAlong (@GeometricallyConnected : MorphismProperty Scheme.{u})
      @Surjective :=
    AlgebraicGeometry.GeometricallyConnected.descendsAlong_surjective
  have hsurj : Surjective (bc k K) := ⟨Function.surjective_to_subsingleton _⟩
  have : GeometricallyConnected f :=
    MorphismProperty.of_pullback_snd_of_descendsAlong (P := @GeometricallyConnected)
      (Q := @Surjective) hsurj ‹_›
  refine ⟨fun K' _ y Z fst snd h => ?_⟩
  have : Smooth (pullback.snd f y) :=
    hbcSmooth.of_isPullback (IsPullback.of_hasPullback f y) hA.smooth
  have : ConnectedSpace ↥(pullback f y) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (pullback.snd f y)
  have : IsIntegral (pullback f y) := isIntegral_of_smooth_of_connectedSpace (pullback.snd f y)
  exact IsIntegral.of_isIso h.isoPullback.inv
end
end ProofImplementation

end Src_DotTwoNeronPort293

section Src_DotTwoNumberFieldValuedCompletionDraft

open IsLocalRing
open scoped NumberField WithZero
namespace DotTwoMerel
noncomputable section

structure NumberFieldValuedCompletion (L : Type) [Field L] [NumberField L]
    (P : Ideal (𝓞 L)) (p : ℕ) where
  F : Type
  [fField : Field F]
  [fCharZero : CharZero F]
  v : Valuation F ℤᵐ⁰
  [vDVR : IsDiscreteValuationRing v.valuationSubring]
  [vAdic : IsAdicComplete (maximalIdeal v.valuationSubring) v.valuationSubring]
  [vHensel : HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
  [vHenselLocal : HenselianLocalRing v.valuationSubring]
  [vResChar : CharP (ResidueField v.valuationSubring) p]
  [vResFinite : Finite (ResidueField v.valuationSubring)]
  embed : L →+* F
  iV : 𝓞 L →+* v.valuationSubring
  iV_frac : ∀ z : 𝓞 L, algebraMap v.valuationSubring F (iV z) = embed (z : L)
  iV_unit : ∀ z : 𝓞 L, z ∉ P → IsUnit (iV z)
  residueEquiv : ResidueField v.valuationSubring ≃+* ((𝓞 L) ⧸ P)
  residue_iV : ∀ z : 𝓞 L,
    residueEquiv (residue v.valuationSubring (iV z)) = Ideal.Quotient.mk P z

theorem exists_numberFieldValuedCompletion {L : Type} [Field L] [NumberField L]
    (P : Ideal (𝓞 L)) [P.IsMaximal] (p : ℕ) (hp : p.Prime) (hpP : (p : 𝓞 L) ∈ P) :
    Nonempty (NumberFieldValuedCompletion L P p) := by
  obtain ⟨C, iR, hi, hu, hr⟩ := exists_numberFieldCompletedDVR_with_intMap P p hp hpP
  let R := C.R
  let F := C.F
  letI : CommRing R := C.rRing
  letI : IsDomain R := C.rDomain
  letI : IsDiscreteValuationRing R := C.rDVR
  letI : IsAdicComplete (maximalIdeal R) R := C.rComplete
  letI : Field F := C.fField
  letI : CharZero F := C.fCharZero
  letI : Algebra R F := C.fAlgebra
  letI : IsFractionRing R F := C.fFrac
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation F
  let eV : R ≃+* v.valuationSubring := IsDiscreteValuationRing.equivValuationSubring
  let iV := eV.toRingHom.comp iR
  let kV := (ResidueField.mapEquiv eV).symm.trans C.residueEquiv
  letI : IsDiscreteValuationRing v.valuationSubring := by
    change IsDiscreteValuationRing ((IsDiscreteValuationRing.maximalIdeal R).valuation F).valuationSubring
    infer_instance
  letI : IsAdicComplete (maximalIdeal v.valuationSubring) v.valuationSubring := by
    have hmap : (maximalIdeal R).map eV.toRingHom = maximalIdeal v.valuationSubring :=
      IsLocalRing.map_ringEquiv_maximalIdeal eV
    rw [← hmap]
    exact ValuationTheory.DiscreteValuationField.isAdicComplete_map_ringEquiv (maximalIdeal R) eV
  letI : HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring) := inferInstance
  letI : HenselianLocalRing v.valuationSubring :=
    { toIsLocalRing := inferInstance
      is_henselian := fun q hq a ha hder => HenselianRing.is_henselian q hq a ha
        (hder.map (Ideal.Quotient.mk (maximalIdeal v.valuationSubring))) }
  letI : Finite (ResidueField v.valuationSubring) := by
    letI : Finite (ResidueField R) := C.resFinite
    exact Finite.of_injective (ResidueField.mapEquiv eV).symm (ResidueField.mapEquiv eV).symm.injective
  letI : CharP (ResidueField v.valuationSubring) p := by
    letI : CharP (ResidueField R) p := C.resChar
    exact (CharP.charP_iff_prime_eq_zero hp).mpr ((ResidueField.mapEquiv eV).symm.injective (by simpa only [map_natCast, map_zero] using (CharP.cast_eq_zero (ResidueField R) p)))
  refine ⟨{
    F := F
    v := v
    embed := C.embed
    iV := iV
    iV_frac := ?_
    iV_unit := ?_
    residueEquiv := kV
    residue_iV := ?_ }⟩
  · intro z
    change algebraMap R F (iR z) = C.embed (z : L)
    exact hi z
  · intro z hz
    exact (hu z hz).map eV.toRingHom
  · intro z
    change C.residueEquiv ((ResidueField.mapEquiv eV).symm
      ((ResidueField.mapEquiv eV) (residue R (iR z)))) = _
    rw [RingEquiv.symm_apply_apply]
    exact hr z
end
end DotTwoMerel

end Src_DotTwoNumberFieldValuedCompletionDraft

section Src_DotTwoOriginalInertiaNeronExtensionDraft

open AlgebraicGeometry CategoryTheory
open GoodReductionJacobian NeronModelInfra IntermediateField
open EtaleFundamentalGroups.Inertia

namespace DotTwoMerel

universe u

private noncomputable local instance s5NIIA {A K L : Type*}
    [CommRing A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [Algebra.IsAlgebraic K L] :
    MulSemiringAction (L ≃ₐ[K] L) (integralClosure A L) :=
  normalizationInertiaImageAction A K L

section Normalization

variable {R K Ω : Type u} [CommRing R] [IsDomain R] [CharZero R]
variable [IsDiscreteValuationRing R] [Field K] [Field Ω]
variable [Algebra R K] [IsFractionRing R K] [Algebra K Ω] [Algebra R Ω]
variable [IsScalarTower R K Ω] [IsGalois K Ω]

theorem formallyUnramified_integralClosure_of_originalInertia_le
    (Q : Ideal (integralClosure R Ω)) [Q.IsMaximal] [Q.LiesOver (IsLocalRing.maximalIdeal R)]
    (F : FiniteGaloisIntermediateField K Ω)
    (hfix : Q.inertia (Ω ≃ₐ[K] Ω) ≤ F.toIntermediateField.fixingSubgroup) :
    Algebra.FormallyUnramified R (integralClosure R F) := by
  letI : IsScalarTower R F Ω :=
    Subalgebra.isScalarTower_mid (S := F.toIntermediateField.toSubalgebra) (α := R) (β := Ω)
  let W := integralClosure R F
  let P : Ideal W := Q.comap (IsScalarTower.toAlgHom R F Ω).mapIntegralClosure
  letI : P.IsPrime := inferInstanceAs
    (Q.comap (IsScalarTower.toAlgHom R F Ω).mapIntegralClosure).IsPrime
  have hbelow : P.under R = Q.under R := by
    ext a
    change (IsScalarTower.toAlgHom R F Ω).mapIntegralClosure (algebraMap R W a) ∈ Q ↔
      algebraMap R (integralClosure R Ω) a ∈ Q
    rw [AlgHom.commutes]
  have hmax : P.under R = IsLocalRing.maximalIdeal R :=
    hbelow.trans (Q.over_def (IsLocalRing.maximalIdeal R)).symm
  letI : P.LiesOver (IsLocalRing.maximalIdeal R) := ⟨hmax.symm⟩
  letI : P.IsMaximal := Ideal.IsIntegral.isMaximal_of_isMaximal_under (R := R) P
    (by rw [hmax]; infer_instance)
  have hrest : (Q.inertia (Ω ≃ₐ[K] Ω)).map (AlgEquiv.restrictNormalHom F) = ⊥ := by
    apply bot_unique
    rintro _ ⟨σ, hσ, rfl⟩
    rw [Subgroup.mem_bot]
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    exact (AlgEquiv.restrictNormal_commutes σ F x).trans
      ((IntermediateField.mem_fixingSubgroup_iff F.toIntermediateField σ).mp (hfix hσ)
        (x : Ω) x.property)
  have hP : P.inertia (F ≃ₐ[K] F) = ⊥ :=
    (integralClosure_inertia_map_eq_finiteGalois_contraction R K Ω F Q).symm.trans hrest
  letI : Module.Finite R W := IsIntegralClosure.finite R K F W
  letI : IsDedekindDomain W := integralClosure.isDedekindDomain R K F
  letI : IsFractionRing W F := integralClosure.isFractionRing_of_finite_extension K F
  letI : Module.IsTorsionFree R F := Module.IsTorsionFree.trans_faithfulSMul R K F
  letI : Module.IsTorsionFree R W := IsIntegralClosure.isTorsionFree R F
  letI : IsGaloisGroup (F ≃ₐ[K] F) R W :=
    IsGaloisGroup.of_isFractionRing (F ≃ₐ[K] F) R W K F
  exact formallyUnramified_of_finiteGalois_trivial_inertia (F ≃ₐ[K] F) P hP

theorem neron_point_extends_over_originalInertia_fixed_coordinateHull
    {C : Type u} [CommRing C] [Algebra K C] [FiniteDimensional K C]
    (φ : C →ₐ[K] Ω)
    (Q : Ideal (integralClosure R Ω)) [Q.IsMaximal] [Q.LiesOver (IsLocalRing.maximalIdeal R)]
    [(Q.inertia (Ω ≃ₐ[K] Ω)).Normal]
    (hfix : ∀ σ ∈ Q.inertia (Ω ≃ₐ[K] Ω), σ.toAlgHom.comp φ = φ)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} (hN : NeronUniqueExtension R K f) :
    let F := singlePointNormalCoordinateField φ
    let W := integralClosure R F
    ∀ (z : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R F))) f),
      ∃ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R W))) f,
        Spec.map (CommRingCat.ofHom (algebraMap W F)) ≫ x.1 = z.1 := by
  intro F W z
  letI : Algebra.FormallyUnramified R W :=
    formallyUnramified_integralClosure_of_originalInertia_le Q F
      (singlePointNormalCoordinateField_fixingSubgroup_of_fixed φ _ hfix)
  exact neron_point_extends_over_unramified_integralClosure hN z

end Normalization

end DotTwoMerel

end Src_DotTwoOriginalInertiaNeronExtensionDraft

section Src_DotTwoSemiabelianTorusRank

open AlgebraicGeometry AlgebraicGeometry.GroupSchemes
open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace DotTwoMerel
universe u

theorem semiabelian_torus_closedImmersion {K : Type u} [Field K]
    {G : CommGrp (Over (Spec (CommRingCat.of K)))} (E : SemiabelianExtension G) :
    IsClosedImmersion E.inclusion.hom.hom.hom.left := by
  let p := E.projection.hom.hom.hom
  let z : G.X ⟶ E.quotient.X := 1
  have : IsSeparated E.quotient.X.hom := inferInstance
  let e := IsLimit.conePointUniqueUpToIso E.isKernel (equalizerIsEqualizer p z)
  have he : e.hom ≫ equalizer.ι p z = E.inclusion.hom.hom.hom :=
    IsLimit.conePointUniqueUpToIso_hom_comp E.isKernel (equalizerIsEqualizer p z) WalkingParallelPair.zero
  rw [← he, Over.comp_left]
  infer_instance

theorem semiabelian_split_torus_rank_bound {K : Type u} [Field K]
    {G : CommGrp (Over (Spec (CommRingCat.of K)))} (E : SemiabelianExtension G)
    {r g : ℕ} (e : E.torus ≅ splitTorus K r)
    (hg : topologicalKrullDim G.X.left ≤ (g : WithBot ℕ∞)) : r ≤ g := by
  let _ := semiabelian_torus_closedImmersion E
  have hdim := E.inclusion.hom.hom.hom.left.isClosedEmbedding.isInducing.topologicalKrullDim_le
  let iso := ((CommGrp.forget (Over (Spec (CommRingCat.of K)))) ⋙ Over.forget _).mapIso e
  have he : topologicalKrullDim E.torus.X.left = topologicalKrullDim (splitTorus K r).X.left :=
    iso.hom.homeomorph.isInducing.topologicalKrullDim_le.antisymm
      iso.inv.homeomorph.isInducing.topologicalKrullDim_le
  have hr : (r : WithBot ℕ∞) ≤ topologicalKrullDim (splitTorus K r).X.left := by
    rw [splitTorus_carrier]
    change (r : WithBot ℕ∞) ≤ topologicalKrullDim (PrimeSpectrum (splitTorusAlgebra K r))
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact splitTorusAlgebra_dim_lower K r
  exact_mod_cast hr.trans ((he.symm.le.trans hdim).trans hg)

end DotTwoMerel

end Src_DotTwoSemiabelianTorusRank

section Src_DotTwoTamePort014

noncomputable section

universe u v

namespace TameAbhyankar.SGA1.TameInertiaCyclicCore

open RamificationTheory.HilbertRamification
open RamificationTheory.HilbertRamification.ValuationSubring

private theorem character_evaluation_injective_of_isCyclic
    (X k : Type*) [Group X] [IsCyclic X] [Field k] :
    ∃ x : X, Function.Injective
      (((MonoidHom.eval : X →* (X →* kˣ) →* kˣ) x)) := by
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := X)
  refine ⟨x, ?_⟩
  intro chi psi heq
  apply MonoidHom.ext
  intro y
  obtain ⟨n, rfl⟩ := hx y
  change chi (x ^ n) = psi (x ^ n)
  rw [map_zpow, map_zpow]
  change chi x = psi x at heq
  exact congrArg (fun z : kˣ ↦ z ^ n) heq

theorem inertiaGroup_isCyclic_of_card_coprime_ringExpChar
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring L)
    [Finite (inertiaGroup K V)]
    (hvalue : valueTrivialInertiaGroup K V = ⊤)
    [IsCyclic
      ((Lˣ ⧸ V.unitGroup) ⧸ baseUnitValueClassSubgroup K V)]
    (hcop : Nat.Coprime (Nat.card (inertiaGroup K V))
      (ringExpChar (IsLocalRing.ResidueField V))) :
    IsCyclic (inertiaGroup K V) := by
  let k := IsLocalRing.ResidueField V
  let : Finite (ramificationGroup K V) :=
    Finite.of_injective (ramificationGroup K V).subtype
      Subtype.coe_injective
  have hramBot : ramificationGroup K V = ⊥ := by
    by_cases hchar : ringChar k = 0
    · let : CharZero k :=
        (CharP.ringChar_zero_iff_CharZero (R := k)).mp hchar
      exact
        TameInertiaRamification.ramificationGroup_eq_bot_of_residue_charZero
          K V
    · have hp : (ringChar k).Prime :=
        CharP.char_prime_of_ne_zero k hchar
      let : Fact (ringChar k).Prime := ⟨hp⟩
      have hramP : IsPGroup (ringChar k) (ramificationGroup K V) :=
        TameInertiaRamification.ramificationGroup_isPGroup_of_residue_charP
          K V (ringChar k)
      obtain ⟨n, hramCard⟩ := IsPGroup.iff_card.mp hramP
      have hramDvd : Nat.card (ramificationGroup K V) ∣
          Nat.card (inertiaGroup K V) :=
        Subgroup.card_subgroup_dvd_card (ramificationGroup K V)
      have hcop' : Nat.Coprime (Nat.card (inertiaGroup K V))
          (ringChar k) := by
        simpa [k, ringExpChar,
          Nat.max_eq_left hp.one_lt.le] using hcop
      have hramOne : Nat.card (ramificationGroup K V) = 1 :=
        Nat.eq_one_of_dvd_coprimes (hcop'.pow_right n) hramDvd
          (hramCard ▸ dvd_rfl)
      exact (Subgroup.eq_bot_iff_card (ramificationGroup K V)).2 hramOne
  let e : inertiaGroup K V ≃* valueTrivialInertiaGroup K V := {
    toFun sigma := ⟨sigma, by rw [hvalue]; trivial⟩
    invFun sigma := sigma
    left_inv _ := rfl
    right_inv _ := rfl
    map_mul' _ _ := rfl }
  let chi := (valueTrivialInertiaCharacterHom K V).comp e.toMonoidHom
  have hchiKerRam : chi.ker = ramificationGroup K V := by
    ext sigma
    change
      valueTrivialInertiaCharacterHom K V (e sigma) = 1 ↔
        sigma ∈ ramificationGroup K V
    rw [← MonoidHom.mem_ker,
      valueTrivialInertiaCharacterHom_mem_ker_iff]
    rfl
  have hchiKer : chi.ker = ⊥ := by
    rw [hchiKerRam, hramBot]
  have hchi : Function.Injective chi := chi.ker_eq_bot_iff.mp hchiKer
  obtain ⟨x, hx⟩ := character_evaluation_injective_of_isCyclic
    ((Lˣ ⧸ V.unitGroup) ⧸ baseUnitValueClassSubgroup K V)
    (IsLocalRing.ResidueField V)
  let ev :
      (((Lˣ ⧸ V.unitGroup) ⧸ baseUnitValueClassSubgroup K V) →*
        (IsLocalRing.ResidueField V)ˣ) →*
          (IsLocalRing.ResidueField V)ˣ :=
    (MonoidHom.eval :
      ((Lˣ ⧸ V.unitGroup) ⧸ baseUnitValueClassSubgroup K V) →*
        ((((Lˣ ⧸ V.unitGroup) ⧸ baseUnitValueClassSubgroup K V) →*
          (IsLocalRing.ResidueField V)ˣ) →*
            (IsLocalRing.ResidueField V)ˣ)) x
  let rho : inertiaGroup K V →* IsLocalRing.ResidueField V :=
    (Units.coeHom (IsLocalRing.ResidueField V)).comp (ev.comp chi)
  apply isCyclic_of_injective_ringHom rho
  exact Units.val_injective.comp (hx.comp hchi)

theorem valuationSubring_maximalIdeal_inertia_eq
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring L) :
    (IsLocalRing.maximalIdeal V).toAddSubgroup.inertia
        (decompositionGroup K V) = inertiaGroup K V := by
  ext sigma
  rw [← residueAction_ker (K := K) V, MonoidHom.mem_ker]
  constructor
  · intro hsigma
    apply RingEquiv.ext
    intro x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    change sigma • (IsLocalRing.residue V a : IsLocalRing.ResidueField V) =
      IsLocalRing.residue V a
    rw [← IsLocalRing.ResidueField.residue_smul]
    rw [(open ValuationTheory.DiscreteValuationField.ResidueField in
      residue_eq_residue_iff_sub_mem_maximalIdeal)]
    exact hsigma a
  · intro hsigma a
    change sigma • a - a ∈ IsLocalRing.maximalIdeal V
    rw [← (open ValuationTheory.DiscreteValuationField.ResidueField in
      residue_eq_residue_iff_sub_mem_maximalIdeal)]
    have happ := congrArg
      (fun e : IsLocalRing.ResidueField V ≃+* IsLocalRing.ResidueField V ↦
        e (IsLocalRing.residue V a)) hsigma
    change sigma • (IsLocalRing.residue V a : IsLocalRing.ResidueField V) =
      IsLocalRing.residue V a at happ
    rwa [← IsLocalRing.ResidueField.residue_smul] at happ

end TameAbhyankar.SGA1.TameInertiaCyclicCore

end

end Src_DotTwoTamePort014

section Src_DotTwoTamePort019

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw

variable {K : Type u} [CommRing K] {A : Scheme.{u}}
  {f : A ⟶ Spec (CommRingCat.of K)} (G : RelativeGroupLaw K f)

private theorem comp_nsmul_idPoint {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    (n : ℕ) (x : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp x (G.nsmul f n idPoint) = G.nsmul t n x := by
  have hid : GoodReductionJacobian.schemeHomOverComp x.1 x.2
      (idPoint : SchemeHomOver f f) = x := by
    apply Subtype.ext
    exact Category.comp_id x.1
  have h := G.nsmul_natural f t x.1 x.2 n idPoint
  rw [hid] at h
  exact h

def torsionSubsetEquivSchemeKerPoints {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of K)) (n : ℕ) :
    G.torsionSubset t n ≃ SchemeHomOver t (G.schemeKerStr n) where
  toFun x := ⟨pullback.lift x.1.1 t (by
    have h := congrArg Subtype.val (comp_nsmul_idPoint G t n x.1)
    have he := congrArg Subtype.val
      (G.one_natural (𝟙 (Spec (CommRingCat.of K))) t t (Category.comp_id t))
    change x.1.1 ≫ G.schemeNsmul n = (G.nsmul t n x.1).1 at h
    rw [x.2] at h
    exact h.trans he.symm), by
      exact pullback.lift_snd _ _ _⟩
  invFun z := ⟨⟨z.1 ≫ pullback.fst (G.schemeNsmul n) (G.one (𝟙 (Spec (CommRingCat.of K)))).1, by
      have hb : pullback.fst (G.schemeNsmul n)
          (G.one (𝟙 (Spec (CommRingCat.of K)))).1 ≫ f = G.schemeKerStr n :=
        G.endKerι_comp_base (G.nsmul f n idPoint)
      rw [Category.assoc, hb]
      exact z.2⟩, by
    apply Subtype.ext
    rw [← comp_nsmul_idPoint]
    change (z.1 ≫ pullback.fst (G.schemeNsmul n)
      (G.one (𝟙 (Spec (CommRingCat.of K)))).1) ≫ G.schemeNsmul n =
      (G.one t).1
    rw [Category.assoc, pullback.condition, ← Category.assoc, z.2]
    exact congrArg Subtype.val
      (G.one_natural (𝟙 (Spec (CommRingCat.of K))) t t (Category.comp_id t))⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact pullback.lift_fst _ _ _
  right_inv z := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans z.2.symm

theorem torsionSubsetEquivSchemeKerPoints_comp_fst {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of K)) (n : ℕ) (x : G.torsionSubset t n) :
    (G.torsionSubsetEquivSchemeKerPoints t n x).1 ≫
        pullback.fst (G.schemeNsmul n) (G.one (𝟙 (Spec (CommRingCat.of K)))).1 = x.1.1 :=
  pullback.lift_fst _ _ _

end GoodReductionJacobian.RelativeGroupLaw

end

end Src_DotTwoTamePort019

section Src_DotTwoTamePort031

universe u
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R S] [Algebra R B]
namespace Algebra

end Algebra
section
open Algebra
@[simp]
lemma AlgHom.equalizerRestrictScalars_apply [Algebra S A] [Algebra S B]
    [IsScalarTower R S A] [IsScalarTower R S B]
    (f g : A →ₐ[S] B) (x) :
    AlgHom.equalizerRestrictScalars R f g x = x :=
  rfl
end

end Src_DotTwoTamePort031

section Src_DotTwoTamePort052

namespace ValuationTheory

noncomputable section

universe u v w x y

namespace DiscreteValuationField
namespace ValuedExtension

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]

section EquivalentBase

variable {Gamma₁ Gamma₂ GammaL : Type*}
variable [LinearOrderedCommGroupWithZero Gamma₁]
variable [LinearOrderedCommGroupWithZero Gamma₂]
variable [LinearOrderedCommGroupWithZero GammaL]

theorem hasExtension_of_isEquiv_base
    {v₁ : Valuation K Gamma₁}
    {v₂ : Valuation K Gamma₂}
    {wL : Valuation L GammaL}
    (h : v₁.IsEquiv v₂) [v₂.HasExtension wL] :
    v₁.HasExtension wL where
  val_isEquiv_comap :=
    h.trans
      (Valuation.HasExtension.val_isEquiv_comap
        (vR := v₂) (vA := wL))

end EquivalentBase

section ComapAlongCompatibleEmbedding

variable {M : Type y} [Field M] [Algebra K M]
variable {GammaK GammaM : Type*}
variable [LinearOrderedCommGroupWithZero GammaK]
variable [LinearOrderedCommGroupWithZero GammaM]

theorem hasExtension_comap_of_algebraMap_compatible
    {vK : Valuation K GammaK}
    {vM : Valuation M GammaM}
    (ι : L →+* M)
    (hι :
      ι.comp (algebraMap K L) =
        algebraMap K M)
    [vK.HasExtension vM] :
    vK.HasExtension (vM.comap ι) where
  val_isEquiv_comap := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro a
    change
      vK a ≤ 1 ↔
        vM (ι (algebraMap K L a)) ≤ 1
    rw [show ι (algebraMap K L a) = algebraMap K M a by
      exact DFunLike.congr_fun hι a]
    exact
      (Valuation.HasExtension.val_map_le_one_iff
        (vR := vK) (vA := vM) a).symm

end ComapAlongCompatibleEmbedding

section LocalValuationSubringMap

variable (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)

theorem valuation_hasExtension_of_local_valuationSubring_map
    (f : base.valuationSubring →+* target.valuationSubring)
    [IsLocalHom f]
    (hcoe : ∀ z : base.valuationSubring,
      ((f z : target.valuationSubring) : L) =
        algebraMap K L (z : K)) :
    base.valuation.HasExtension target.valuation := by
  apply Valuation.HasExtension.ofComapInteger
  ext z
  change
    algebraMap K L z ∈ target.valuation.valuationSubring ↔
      z ∈ base.valuation.valuationSubring
  constructor
  · intro hzTarget
    by_contra hzBase
    have hz_ne : z ≠ 0 := by
      intro hz
      subst z
      exact hzBase base.valuation.valuationSubring.zero_mem
    have hinvNonunit :
        z⁻¹ ∈ base.valuation.valuationSubring.nonunits :=
      (base.valuation.valuationSubring.inv_mem_nonunits_iff).2
        (Or.inr hzBase)
    let zinverse : base.valuationSubring :=
      ⟨z⁻¹,
        base.valuation.valuationSubring.nonunits_subset hinvNonunit⟩
    have hzinverseMaximal :
        zinverse ∈ IsLocalRing.maximalIdeal base.valuationSubring := by
      apply
        base.valuation.valuationSubring.coe_mem_nonunits_iff.mp
      exact hinvNonunit
    have hmapMaximal :
        f zinverse ∈ IsLocalRing.maximalIdeal target.valuationSubring :=
      map_nonunit f zinverse hzinverseMaximal
    let ztarget : target.valuationSubring :=
      ⟨algebraMap K L z, hzTarget⟩
    have hproduct : f zinverse * ztarget = 1 := by
      apply Subtype.ext
      change
        ((f zinverse : target.valuationSubring) : L) *
            algebraMap K L z =
          1
      rw [hcoe]
      change algebraMap K L (z⁻¹) * algebraMap K L z = 1
      rw [← map_mul, inv_mul_cancel₀ hz_ne, map_one]
    have hone :
        (1 : target.valuationSubring) ∈
          IsLocalRing.maximalIdeal target.valuationSubring := by
      rw [← hproduct]
      exact
        (IsLocalRing.maximalIdeal target.valuationSubring).mul_mem_right
          ztarget hmapMaximal
    exact
      (IsLocalRing.maximalIdeal.isMaximal target.valuationSubring).isPrime.one_notMem
        hone
  · intro hzBase
    let zbase : base.valuationSubring := ⟨z, hzBase⟩
    have hzMap :
        ((f zbase : target.valuationSubring) : L) ∈
          target.valuation.valuationSubring :=
      (f zbase).property
    rwa [hcoe] at hzMap

theorem valuation_hasExtension_of_valuationSubring_equiv
    (e : base.valuationSubring ≃+* target.valuationSubring)
    (hcoe : ∀ z : base.valuationSubring,
      ((e z : target.valuationSubring) : L) =
        algebraMap K L (z : K)) :
    base.valuation.HasExtension target.valuation := by
  let : IsLocalHom e.toRingHom :=
    IsLocalHom.of_surjective e.toRingHom e.surjective
  exact
    valuation_hasExtension_of_local_valuationSubring_map
      base target e.toRingHom hcoe

end LocalValuationSubringMap

section Pullback

variable (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
variable [base.valuation.HasExtension target.valuation]

theorem comap_valuationSubring_eq_base :
    target.valuation.valuationSubring.comap (algebraMap K L) =
      base.valuation.valuationSubring := by
  ext a
  change target.valuation (algebraMap K L a) ≤ 1 ↔ base.valuation a ≤ 1
  exact Valuation.HasExtension.val_map_le_one_iff
    (vR := base.valuation) (vA := target.valuation) a

theorem comap_valuationSubring_eq_base_of_hasExtension
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : Valuation L Gamma') [base.valuation.HasExtension v'] :
    v'.valuationSubring.comap (algebraMap K L) =
      base.valuation.valuationSubring := by
  ext a
  change v' (algebraMap K L a) ≤ 1 ↔ base.valuation a ≤ 1
  exact Valuation.HasExtension.val_map_le_one_iff
    (vR := base.valuation) (vA := v') a

end Pullback

section Comparison

variable (target : CompleteDVF.{w, x} L)

theorem valuation_isEquiv_of_valuationSubring_eq
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : Valuation L Gamma')
    (hsub : target.valuation.valuationSubring = v'.valuationSubring) :
    target.valuation.IsEquiv v' :=
  (Valuation.isEquiv_iff_valuationSubring target.valuation v').2 hsub

theorem valuationSubring_eq_of_valuation_isEquiv
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    {v' : Valuation L Gamma'}
    (h : target.valuation.IsEquiv v') :
    target.valuation.valuationSubring = v'.valuationSubring :=
  (Valuation.isEquiv_iff_valuationSubring target.valuation v').1 h

theorem valuation_isEquiv_iff_valuationSubring_eq
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : Valuation L Gamma') :
    target.valuation.IsEquiv v' ↔
      target.valuation.valuationSubring = v'.valuationSubring :=
  Valuation.isEquiv_iff_valuationSubring target.valuation v'

theorem valuationSubring_eq_iff_mem_valuationSubring
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : Valuation L Gamma') :
    target.valuation.valuationSubring = v'.valuationSubring ↔
      ∀ z : L, z ∈ target.valuation.valuationSubring ↔
        z ∈ v'.valuationSubring := by
  constructor
  · intro h z
    rw [h]
  · exact fun h => SetLike.ext h

theorem valuation_isEquiv_iff_mem_valuationSubring
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : Valuation L Gamma') :
    target.valuation.IsEquiv v' ↔
      ∀ z : L, z ∈ target.valuation.valuationSubring ↔
        z ∈ v'.valuationSubring := by
  rw [valuation_isEquiv_iff_valuationSubring_eq target v',
    valuationSubring_eq_iff_mem_valuationSubring target v']

theorem valuation_isEquiv_of_mem_valuationSubring_iff
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : Valuation L Gamma')
    (hmem : ∀ z : L,
      z ∈ target.valuation.valuationSubring ↔ z ∈ v'.valuationSubring) :
    target.valuation.IsEquiv v' :=
  valuation_isEquiv_of_valuationSubring_eq target v' (SetLike.ext hmem)

end Comparison
end ValuedExtension
end DiscreteValuationField
end
end ValuationTheory

end Src_DotTwoTamePort052

section Src_DotTwoTateLevelDetDraft

open DotTwoTateCharpoly Stacks.TorsionCount
open scoped Matrix

namespace DotTwoMerel
noncomputable section

variable {l r : ℕ} [Fact l.Prime] {M : Type*} [AddCommGroup M]
variable {G : Type*} [Group G] [DistribMulAction G M]

abbrev TatePointEnd (M G : Type*) [AddCommGroup M] [Group G] [DistribMulAction G M] :=
  G →* AddMonoid.End M

def tatePointAction : TatePointEnd M G where
  toFun s := DistribSMul.toAddMonoidHom M s
  map_one' := AddMonoidHom.ext fun x => one_smul G x
  map_mul' s t := AddMonoidHom.ext fun x => mul_smul s t x

def tateDetBasis (b : Module.Basis (Fin r) ℤ_[l] (TateModule l M)) : G →* ℤ_[l]ˣ :=
  (Matrix.detMonoidHom.comp ((endMatrix b).toRingHom.toMonoidHom.comp
    (tatePointAction (M := M) (G := G)))).toHomUnits

def padicUnitReduce (l : ℕ) [Fact l.Prime] (n : ℕ) : ℤ_[l]ˣ →* (ZMod (l ^ n))ˣ :=
  Units.map (PadicInt.toZModPow (p := l) n).toMonoidHom

def tateDetMod (b : Module.Basis (Fin r) ℤ_[l] (TateModule l M)) (n : ℕ) :
    G →* (ZMod (l ^ n))ˣ :=
  (padicUnitReduce l n).comp (tateDetBasis (G := G) b)

theorem tateDetBasis_coe (b : Module.Basis (Fin r) ℤ_[l] (TateModule l M)) (s : G) :
    ((tateDetBasis b s : ℤ_[l]ˣ) : ℤ_[l]) =
      LinearMap.det (nativeTateAction l G M s) := by
  change (LinearMap.toMatrix b b (nativeTateAction l G M s)).det = _
  exact LinearMap.det_toMatrix b _

theorem tateDetMod_coe (b : Module.Basis (Fin r) ℤ_[l] (TateModule l M)) (n : ℕ) (s : G) :
    ((tateDetMod b n s : (ZMod (l ^ n))ˣ) : ZMod (l ^ n)) =
      ((endMatrix b (tatePointAction (M := M) s)).map (PadicInt.toZModPow n)).det := by
  change PadicInt.toZModPow n (endMatrix b (tatePointAction (M := M) s)).det = _
  exact RingHom.map_det _ _

theorem level_endMatrix_eq_of_eq_on_tors
    (b : Module.Basis (Fin r) ℤ_[l] (TateModule l M))
    (hcard : ∀ j : ℕ, Nat.card (tors M (l ^ j)) = (l ^ j) ^ r)
    (n : ℕ) (u v : AddMonoid.End M) (h : ∀ x : tors M (l ^ n), u (x : M) = v (x : M)) :
    (endMatrix b u).map (PadicInt.toZModPow n) = (endMatrix b v).map (PadicInt.toZModPow n) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro c
  apply (levelMap_bijective b hcard n).injective
  apply Subtype.ext
  rw [levelMap_matrix b u n, levelMap_matrix b v n]
  exact h (levelMap b n c)

theorem tateDetMod_eq_of_eq_on_tors
    (b : Module.Basis (Fin r) ℤ_[l] (TateModule l M))
    (hcard : ∀ j : ℕ, Nat.card (tors M (l ^ j)) = (l ^ j) ^ r)
    (n : ℕ) (s t : G) (h : ∀ x : tors M (l ^ n), s • (x : M) = t • (x : M)) :
    tateDetMod b n s = tateDetMod b n t := by
  apply Units.ext
  rw [tateDetMod_coe, tateDetMod_coe,
    level_endMatrix_eq_of_eq_on_tors b hcard n (tatePointAction (M := M) s)
      (tatePointAction (M := M) t) h]

theorem tateDetMod_eq_one_of_fixes_tors
    (b : Module.Basis (Fin r) ℤ_[l] (TateModule l M))
    (hcard : ∀ j : ℕ, Nat.card (tors M (l ^ j)) = (l ^ j) ^ r)
    (n : ℕ) (s : G) (h : ∀ x : tors M (l ^ n), s • (x : M) = (x : M)) :
    tateDetMod b n s = 1 := by
  rw [← (tateDetMod (G := G) b n).map_one]
  apply tateDetMod_eq_of_eq_on_tors b hcard n s 1
  intro x
  simpa only [one_smul] using h x

end
end DotTwoMerel

end Src_DotTwoTateLevelDetDraft

section Src_DotTwoTensorKernelObstructionDraft

open Polynomial
open scoped TensorProduct
namespace DotTwoMerel

theorem unipotent_eq_zero_of_tensor_reciprocal_kernel
    {K E W M : Type*} [Field K] [Field E] [IsAlgClosed E] [CharZero E] [Algebra K E]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    [AddCommGroup M] [Module E M] [Module.Finite E M]
    (q g d : ℕ) (hq : 1 < q) (U : Module.End E M) (F : M ≃ₗ[E] M)
    (hU : IsNilpotent U) (hF : U.ker ≤ U.ker.comap F.toLinearMap)
    (hConj : F.toLinearMap * U * F.symm.toLinearMap = (1 + U) ^ q - 1)
    (hDetF : F.toLinearMap.det = (q : E) ^ g)
    (hDetK : (F.toLinearMap.restrict (p := U.ker) (q := U.ker) (fun _ hx => hF hx)).det = (q : E) ^ d)
    (hDimV : Module.finrank E M = 2 * g) (hDimK : Module.finrank E U.ker = 2 * d)
    (A : Module.End K W) (e : (E ⊗[K] W) ≃ₗ[E] ↥U.ker)
    (he : e.conj (A.baseChange E) = F.toLinearMap.restrict (p := U.ker) (q := U.ker) (fun _ hx => hF hx))
    (P : ℤ[X]) (hCP : A.charpoly = P.map (Int.castRingHom K))
    (hRec : ∀ a : E, a ≠ 0 → aeval a P = 0 → IsIntegral ℤ ((q : E) / a)) : U = 0 := by
  let B : Module.End E ↥U.ker := F.toLinearMap.restrict (p := U.ker) (q := U.ker) (fun _ hx => hF hx)
  have hKer := reciprocal_eigen_integral_of_tensor_int_charpoly
    (K := K) (E := E) (W := W) (T := ↥U.ker) A B e he P q hCP hRec
  exact unipotent_eq_zero_of_reciprocal_kernel_eigenvalues q g d hq U F hU hF hConj
    hDetF hDetK hDimV hDimK hKer
end DotTwoMerel

end Src_DotTwoTensorKernelObstructionDraft

section Src_DotTwoTorusRestriction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace DotTwoMerel
noncomputable section
universe u
variable {K : Type u} [Field K]

def TorusProperHomTrivial : Prop :=
  ∀ (T A : (CommGrp (Over (Spec (CommRingCat.of (K)))))), IsTorus T → IsProper A.X.hom →
    ∀ f : T ⟶ A, f.hom.hom.hom = 1

variable {G H : (CommGrp (Over (Spec (CommRingCat.of (K)))))} (E : SemiabelianExtension G) (F : SemiabelianExtension H)
variable (hzero : TorusProperHomTrivial (K := K))

include hzero in
private theorem torusComp_eq_one (g : G ⟶ H) :
    (E.inclusion.hom.hom.hom ≫ g.hom.hom.hom) ≫ F.projection.hom.hom.hom = 1 := by
  have h := hzero E.torus F.quotient E.torus_isTorus
    (inferInstance : IsProper F.quotient.X.hom) (E.inclusion ≫ g ≫ F.projection)
  change E.inclusion.hom.hom.hom ≫ g.hom.hom.hom ≫ F.projection.hom.hom.hom = 1 at h
  simpa only [Category.assoc] using h

def torusRestrictUnderlying (g : G ⟶ H) : E.torus.X ⟶ F.torus.X :=
  Fork.IsLimit.lift F.isKernel (E.inclusion.hom.hom.hom ≫ g.hom.hom.hom)
    ((torusComp_eq_one E F hzero g).trans (MonObj.comp_one _).symm)

theorem torusRestrictUnderlying_fac (g : G ⟶ H) :
    torusRestrictUnderlying E F hzero g ≫ F.inclusion.hom.hom.hom =
      E.inclusion.hom.hom.hom ≫ g.hom.hom.hom :=
  Fork.IsLimit.lift_ι' F.isKernel _ _

def torusRestrict (g : G ⟶ H) : E.torus ⟶ F.torus := by
  let i := E.inclusion.hom.hom.hom
  let j := F.inclusion.hom.hom.hom
  let w := g.hom.hom.hom
  let v := torusRestrictUnderlying E F hzero g
  have hv : v ≫ j = i ≫ w := torusRestrictUnderlying_fac E F hzero g
  letI : Mono j := F.inclusion_mono
  letI : IsMonHom v := by
    constructor
    · apply (cancel_mono j).mp
      rw [Category.assoc, hv, ← Category.assoc, IsMonHom.one_hom i,
        IsMonHom.one_hom w, IsMonHom.one_hom j]
    · apply (cancel_mono j).mp
      calc
        (μ[E.torus.X] ≫ v) ≫ j = μ[E.torus.X] ≫ (i ≫ w) := by rw [Category.assoc, hv]
        _ = ((i ≫ w) ⊗ₘ (i ≫ w)) ≫ μ[H.X] := IsMonHom.mul_hom _
        _ = ((v ≫ j) ⊗ₘ (v ≫ j)) ≫ μ[H.X] := by rw [hv]
        _ = (v ⊗ₘ v) ≫ ((j ⊗ₘ j) ≫ μ[H.X]) := by
          rw [← tensorHom_comp_tensorHom, Category.assoc]
        _ = ((v ⊗ₘ v) ≫ μ[F.torus.X]) ≫ j := by
          rw [Category.assoc, IsMonHom.mul_hom j]
  exact InducedCategory.homMk (Grp.homMk v)

theorem torusRestrict_fac (g : G ⟶ H) :
    (torusRestrict E F hzero g).hom.hom.hom ≫ F.inclusion.hom.hom.hom =
      E.inclusion.hom.hom.hom ≫ g.hom.hom.hom :=
  torusRestrictUnderlying_fac E F hzero g

def pointwiseTorusProduct {A B : (CommGrp (Over (Spec (CommRingCat.of (K)))))} (f g : A ⟶ B) : A ⟶ B :=
  InducedCategory.homMk (f.hom * g.hom)

theorem pointwiseTorusProduct_hom {A B : (CommGrp (Over (Spec (CommRingCat.of (K)))))} (f g : A ⟶ B) :
    (pointwiseTorusProduct f g).hom.hom.hom = f.hom.hom.hom * g.hom.hom.hom := by
  change (f.hom * g.hom).hom.hom = _
  rw [Grp.Hom.hom_mul, Mon.Hom.hom_mul]

def pointwiseTorusUnit (A B : (CommGrp (Over (Spec (CommRingCat.of (K)))))) : A ⟶ B :=
  InducedCategory.homMk (1 : A.toGrp ⟶ B.toGrp)

theorem pointwiseTorusUnit_hom (A B : (CommGrp (Over (Spec (CommRingCat.of (K)))))) :
    (pointwiseTorusUnit A B).hom.hom.hom = 1 := by
  change (1 : A.toGrp ⟶ B.toGrp).hom.hom = _
  rw [Grp.Hom.hom_one, Mon.Hom.hom_one]

theorem torusRestrict_id :
    torusRestrict E E hzero (𝟙 G) = 𝟙 E.torus := by
  apply InducedCategory.hom_ext
  apply Grp.hom_ext
  let := E.inclusion_mono
  apply (cancel_mono E.inclusion.hom.hom.hom).mp
  rw [torusRestrict_fac]
  change E.inclusion.hom.hom.hom ≫ 𝟙 _ = 𝟙 _ ≫ E.inclusion.hom.hom.hom
  simp

theorem torusRestrict_comp {J : (CommGrp (Over (Spec (CommRingCat.of (K)))))} (Q : SemiabelianExtension J)
    (g : G ⟶ H) (h : H ⟶ J) :
    torusRestrict E Q hzero (g ≫ h) =
      torusRestrict E F hzero g ≫ torusRestrict F Q hzero h := by
  apply InducedCategory.hom_ext
  apply Grp.hom_ext
  let := Q.inclusion_mono
  apply (cancel_mono Q.inclusion.hom.hom.hom).mp
  rw [torusRestrict_fac]
  change E.inclusion.hom.hom.hom ≫ (g.hom.hom.hom ≫ h.hom.hom.hom) =
    ((torusRestrict E F hzero g).hom.hom.hom ≫
      (torusRestrict F Q hzero h).hom.hom.hom) ≫ Q.inclusion.hom.hom.hom
  rw [Category.assoc, torusRestrict_fac]
  simp only [← Category.assoc, torusRestrict_fac]

theorem torusRestrict_add (g h : G ⟶ H) :
    torusRestrict E F hzero (pointwiseTorusProduct g h) =
      pointwiseTorusProduct (torusRestrict E F hzero g) (torusRestrict E F hzero h) := by
  apply InducedCategory.hom_ext
  apply Grp.hom_ext
  let := F.inclusion_mono
  apply (cancel_mono F.inclusion.hom.hom.hom).mp
  rw [torusRestrict_fac, pointwiseTorusProduct_hom, pointwiseTorusProduct_hom,
    MonObj.mul_comp, MonObj.comp_mul, torusRestrict_fac, torusRestrict_fac]

theorem torusRestrict_zero :
    torusRestrict E F hzero (pointwiseTorusUnit G H) = pointwiseTorusUnit E.torus F.torus := by
  apply InducedCategory.hom_ext
  apply Grp.hom_ext
  let := F.inclusion_mono
  apply (cancel_mono F.inclusion.hom.hom.hom).mp
  rw [torusRestrict_fac, pointwiseTorusUnit_hom, pointwiseTorusUnit_hom,
    MonObj.comp_one, MonObj.one_comp]
end
end DotTwoMerel

end Src_DotTwoTorusRestriction

section Src_DotTwoZeroTorus

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace DotTwoMerel
universe u

theorem semiabelian_projection_mono_of_terminal_torus
    {K : Type u} [Field K] {G : CommGrp (Over (Spec (CommRingCat.of K)))}
    (E : SemiabelianExtension G) (ht : IsTerminal E.torus.X) :
    Mono E.projection.hom.hom.hom := by
  constructor
  intro T x y h
  let p := E.projection.hom.hom.hom
  have hp : (x * y⁻¹) ≫ p = 1 := by
    rw [MonObj.mul_comp, GrpObj.inv_comp]
    change (x ≫ p) * (y ≫ p)⁻¹ = 1
    rw [h, mul_inv_cancel]
  obtain ⟨z, hz⟩ := (E.point_exact T ▸ show (x * y⁻¹) ∈ {g : T ⟶ G.X | g ≫ p = 1} from hp)
  have h1 : z = 1 := ht.hom_ext _ _
  change z ≫ E.inclusion.hom.hom.hom = x * y⁻¹ at hz
  rw [h1, MonObj.one_comp] at hz
  exact mul_inv_eq_one.mp hz.symm

theorem semiabelian_projection_scheme_mono_of_terminal_torus
    {K : Type u} [Field K] {G : CommGrp (Over (Spec (CommRingCat.of K)))}
    (E : SemiabelianExtension G) (ht : IsTerminal E.torus.X) :
    Mono E.projection.hom.hom.hom.left := by
  let p := E.projection.hom.hom.hom
  let _ := semiabelian_projection_mono_of_terminal_torus E ht
  constructor
  intro T x y h
  have hbase : x ≫ G.X.hom = y ≫ G.X.hom := by
    rw [← Over.w p, ← Category.assoc, ← Category.assoc, h]
  let T' : Over (Spec (CommRingCat.of K)) := Over.mk (x ≫ G.X.hom)
  let x' : T' ⟶ G.X := Over.homMk x rfl
  let y' : T' ⟶ G.X := Over.homMk y hbase.symm
  have h' : x' ≫ p = y' ≫ p := Over.OverMorphism.ext h
  exact congrArg Over.Hom.left ((cancel_mono p).mp h')

theorem semiabelian_projection_isIso_of_zero_split_torus
    {K : Type u} [Field K] {G : CommGrp (Over (Spec (CommRingCat.of K)))}
    (E : SemiabelianExtension G) (e : E.torus ≅ GroupSchemes.splitTorus K 0) :
    IsIso E.projection.hom.hom.hom.left := by
  let ht := (GroupSchemes.splitTorusZeroIsTerminal K).ofIso
    ((CommGrp.forget (Over (Spec (CommRingCat.of K)))).mapIso e).symm
  let _ := semiabelian_projection_scheme_mono_of_terminal_torus E ht
  let _ := E.projection_smooth
  let _ := E.projection_surjective
  let _ : IsOpenImmersion E.projection.hom.hom.hom.left := IsOpenImmersion.of_flat_of_mono _
  exact (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩

end DotTwoMerel

end Src_DotTwoZeroTorus
