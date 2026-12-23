import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Valuation.RamificationGroup
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Util.WithWeakNamespace
import Conjectures.Erdos.MerelMaximalWeil.M007
import Conjectures.Erdos.MerelMaximalWeil.M009
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M021
import Conjectures.Erdos.MerelMaximalWeil.M023
import Conjectures.Erdos.MerelMaximalWeil.M033
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M041
import Conjectures.Erdos.MerelMaximalWeil.M046
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M051
import Conjectures.Erdos.MerelMaximalWeil.M052
import Conjectures.Erdos.MerelMaximalWeil.M054
import Conjectures.Erdos.MerelMaximalWeil.M055
import Conjectures.Erdos.MerelMaximalWeil.M056
import Conjectures.Erdos.MerelMaximalWeil.M122

section Src_DotTwoActualFrobeniusDetDraft

open CategoryTheory AlgebraicGeometry Polynomial

namespace DotTwoActualFrobeniusDet

open DotTwoFrobeniusKernel DotTwoActualFrobeniusResultant DotTwoFrobeniusDegreeZero

private theorem resultant_C_sub_X (P : ℚ[X]) (b : ℚ) (he : Even P.natDegree) :
    P.resultant (C b - X) = P.eval b := by
  have hdeg : (C b - (X : ℚ[X])).natDegree = 1 := by
    rw [← neg_sub (X : ℚ[X]) (C b), natDegree_neg, natDegree_X_sub_C]
  have heq : C b - (X : ℚ[X]) = C (-1) * (X - C b) := by
    rw [map_neg, C_1, neg_mul, one_mul, neg_sub]
  rw [hdeg, heq, resultant_C_mul_right, resultant_X_sub_C_right _ _ _ le_rfl,
    he.neg_one_pow, one_mul, one_mul]

private theorem det_baseChange_of_matrix_charpoly
    {ℓ g q : ℕ} [Fact ℓ.Prime] {M : Type*} [AddCommGroup M]
    (b : Module.Basis (Fin (2 * g)) ℤ_[ℓ] (TateModule ℓ M))
    (u : AddMonoid.End M) (P : ℤ[X])
    (hM : ((DotTwoTateCharpoly.endMatrix b u).map (PadicInt.Coe.ringHom (p := ℓ))).charpoly =
      (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ_[ℓ]))
    (h0 : P.eval 0 = (q : ℤ) ^ g) :
    LinearMap.det ((TateModule.map ℓ u).baseChange ℚ_[ℓ]) = (q : ℚ_[ℓ]) ^ g := by
  letI := Module.Free.of_basis b
  letI := Module.Finite.of_basis b
  rw [LinearMap.det_baseChange, ← LinearMap.det_toMatrix b]
  change algebraMap ℤ_[ℓ] ℚ_[ℓ] (DotTwoTateCharpoly.endMatrix b u).det = _
  rw [RingHom.map_det]
  exact det_eq_card_pow_of_degree_charpoly _ P hM h0

theorem exists_actual_frobenius_det
    {K : Type} [Field K] [Fintype K] {A : Over (Spec (.of K))}
    (G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ A))
    (hA : MerelFD.IsAV A G) {g : ℕ} (hg : 1 ≤ g)
    (hdim : topologicalKrullDim A.left = g) (F : A ⟶ A)
    (hF : FrobLocal.FrobOnPoints F) (y : A.left)
    (p ℓ : ℕ) [CharP K p] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ) :
    let _ := G A
    let _ := G (MerelFD.testObj K)
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = 2 * g ∧
      (∀ n : ℕ, n.Coprime (Fintype.card K) → ∀ z : A.left,
        P.eval (n : ℤ) = ((n • (𝟙 A : A ⟶ A) - F).left.finrank z : ℤ)) ∧
      P.eval 0 = (Fintype.card K : ℤ) ^ g ∧
      ∃ u : AddMonoid.End (MerelFD.testObj K ⟶ A),
        (∀ (i : ℕ) (x : MerelFD.testObj K ⟶ A), x ≫ (End.of F ^ i).asHom = (u ^ i) x) ∧
        Nonempty (Module.Basis (Fin (2 * g)) ℤ_[ℓ]
          (TateModule ℓ (MerelFD.testObj K ⟶ A))) ∧
        (∀ b : Module.Basis (Fin (2 * g)) ℤ_[ℓ] (TateModule ℓ (MerelFD.testObj K ⟶ A)),
          ((DotTwoTateCharpoly.endMatrix b u).map (PadicInt.Coe.ringHom (p := ℓ))).charpoly =
            (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ_[ℓ])) ∧
        LinearMap.det ((TateModule.map ℓ u).baseChange ℚ_[ℓ]) = (Fintype.card K : ℚ_[ℓ]) ^ g := by
  classical
  let _ := G A
  let _ := G (MerelFD.testObj K)
  let _ : IsProper A.hom := hA.1
  let _ : GeometricallyConnected A.hom := hA.2.2.1
  let _ : Smooth A.hom := hA.2.1
  let _ : AlgebraicGeometry.IsReduced A.left :=
    MerelFD.Rigidity.reduced_of_smooth A.hom (fun R _ _ _ => FrobLocal.smooth_reduced K R)
  obtain ⟨P, hm, hd, hr⟩ := exists_finrank_eq_resultant G hA hg hdim F hF y
  obtain ⟨u, hu⟩ := MerelFD.frobActs G hA (End.of F) hF
  let χ := P.map (Int.castRingHom ℚ)
  have hχ : χ.Monic := hm.map _
  have hχg : χ.natDegree = 2 * g :=
    (Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) P).trans hd
  have hPe (n : ℕ) (hn : n.Coprime (Fintype.card K)) (z : A.left) :
      P.eval (n : ℤ) = ((n • (𝟙 A : A ⟶ A) - F).left.finrank z : ℤ) := by
    let R : ℤ[X] := C (n : ℤ) - X
    have hR : R.coeff 0 = (n : ℤ) := by simp [R]
    have hfin := geomEval_finiteEtale_pos G hA F hF R n hR hn
    have hgeom : geomEval G F R = n • (𝟙 A : A ⟶ A) - F := by
      change geomEval G F (C (n : ℤ) - X) = n • (𝟙 A : A ⟶ A) - F
      rw [← neg_sub (X : ℤ[X]) (C (n : ℤ)), geomEval_neg, geomEval_line, neg_neg]
    have hRmap : R.map (Int.castRingHom ℚ) = C (n : ℚ) - X := by simp [R]
    have hres : ((geomEval G F R).left.finrank y : ℚ) = χ.eval (n : ℚ) := by
      have h := hr R hfin
      change _ = χ.resultant (R.map (Int.castRingHom ℚ)) at h
      rw [hRmap, resultant_C_sub_X χ (n : ℚ) (hχg.symm ▸ even_two_mul g)] at h
      exact h
    have hz : (geomEval G F R).left.finrank z = (geomEval G F R).left.finrank y :=
      (kernel_card G hA F z u hu R hfin).symm.trans (kernel_card G hA F y u hu R hfin)
    apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℚ))
    calc
      ((P.eval (n : ℤ) : ℤ) : ℚ) = χ.eval (n : ℚ) := by
        simpa only [χ, Int.coe_castRingHom, Int.cast_natCast] using
          (Polynomial.eval_map_apply (p := P) (f := Int.castRingHom ℚ) (n : ℤ)).symm
      _ = ((geomEval G F R).left.finrank z : ℚ) := by rw [hz, hres]
      _ = _ := by rw [hgeom, Int.cast_natCast]
  have hzero : P.eval 0 = (Fintype.card K : ℤ) ^ g :=
    eval_zero_of_degree_evaluations G hA hdim F hF y P (fun n hn => hPe n hn y)
  let law : MerelFD.Intersection.PointLaw A := ⟨G, hA.2.2.2⟩
  have hstalk := MerelFD.Intersection.frobeniusOnStalks_of_affine F
    (fun j _ => FrobLocal.affine_frob F hF j)
  have hpull : MerelFD.HasPullbackData G g F y :=
    MerelFD.Intersection.normalized_degree (AlgebraicClosure K) law hdim F
      (fun I hI n => MerelFD.Intersection.comap_frobenius_pow_baseChange F hstalk I hI n _)
      y (MerelFD.Cube.has_polarization (AlgebraicClosure K) law)
  obtain ⟨d, hp, hq⟩ := FiniteField.card K p
  have hcard (n : ℕ) :
      Nat.card (Stacks.TorsionCount.tors (MerelFD.testObj K ⟶ A) (ℓ ^ n)) =
        (ℓ ^ n) ^ (2 * g) := by
    have hn : (ℓ ^ n).Coprime (Fintype.card K) := by
      rw [hq]
      exact Nat.coprime_pow_primes n d (Fact.out : ℓ.Prime) hp hpℓ.symm
    exact geom_torsion_card G hA F hF y hpull (ℓ ^ n) hn
  have hBasis : Nonempty (Module.Basis (Fin (2 * g)) ℤ_[ℓ]
      (TateModule ℓ (MerelFD.testObj K ⟶ A))) :=
    TateModule.nonempty_basis_of_card_torsionBy ℓ (2 * g) hcard
  have hker (R : ℤ[X]) (hR : ¬ (p : ℤ) ∣ R.coeff 0) :
      (Nat.card (aeval u R).ker : ℚ) = Stacks.Polynomial.normForm χ R := by
    have hf := geomEval_finiteEtale G hA F hF p R hR
    rw [Stacks.Polynomial.normForm_eq_resultant hχ, kernel_card G hA F y u hu R hf]
    exact hr R hf
  have hM (b : Module.Basis (Fin (2 * g)) ℤ_[ℓ] (TateModule ℓ (MerelFD.testObj K ⟶ A))) :
      ((DotTwoTateCharpoly.endMatrix b u).map (PadicInt.Coe.ringHom (p := ℓ))).charpoly =
        χ.map (algebraMap ℚ ℚ_[ℓ]) :=
    DotTwoTateCharpoly.charpoly_eq_of_kernel_normForm b hcard u p hp hpℓ χ hχ hχg hker
  let b := hBasis.some
  exact ⟨P, hm, hd, hPe, hzero, u, hu, hBasis, hM,
    det_baseChange_of_matrix_charpoly b u P (hM b) hzero⟩

theorem actual_frobenius_det
    {K : Type} [Field K] [Fintype K] {A : Over (Spec (.of K))}
    (G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ A))
    (hA : MerelFD.IsAV A G) {g : ℕ} (hg : 1 ≤ g)
    (hdim : topologicalKrullDim A.left = g) (F : A ⟶ A)
    (hF : FrobLocal.FrobOnPoints F) (y : A.left)
    (p ℓ : ℕ) [CharP K p] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ) :
    let _ := G (MerelFD.testObj K)
    ∀ u : AddMonoid.End (MerelFD.testObj K ⟶ A),
      (∀ x : MerelFD.testObj K ⟶ A, u x = x ≫ F) →
      LinearMap.det ((TateModule.map ℓ u).baseChange ℚ_[ℓ]) = (Fintype.card K : ℚ_[ℓ]) ^ g := by
  let _ := G (MerelFD.testObj K)
  change ∀ u : AddMonoid.End (MerelFD.testObj K ⟶ A),
    (∀ x : MerelFD.testObj K ⟶ A, u x = x ≫ F) →
    LinearMap.det ((TateModule.map ℓ u).baseChange ℚ_[ℓ]) = (Fintype.card K : ℚ_[ℓ]) ^ g
  intro u hu
  obtain ⟨_, _, _, _, _, v, hv, _, _, hd⟩ :=
    exists_actual_frobenius_det G hA hg hdim F hF y p ℓ hpℓ
  have he : u = v := by
    apply AddMonoidHom.ext
    intro x
    have hx := hv 1 x
    rw [pow_one (End.of F), pow_one v] at hx
    change x ≫ F = v x at hx
    exact (hu x).trans hx
  rw [he]
  exact hd

end DotTwoActualFrobeniusDet

end Src_DotTwoActualFrobeniusDetDraft

section Src_DotTwoActualKernelLawDraft

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open GoodReductionJacobian GoodReductionJacobian.RelativeGroupLaw

namespace DotTwoMerel.ActualKernelLawDraft

noncomputable section

universe u

section Kernel

variable {k : Type u} [Field k] {G A : Scheme.{u}}
  {f : G ⟶ Spec (CommRingCat.of k)} {fA : A ⟶ Spec (CommRingCat.of k)}

abbrev kerScheme (LA : RelativeGroupLaw k fA) (π : SchemeHomOver f fA) : Scheme.{u} :=
  pullback π.1 (LA.one (𝟙 (Spec (CommRingCat.of k)))).1

abbrev kerStr (LA : RelativeGroupLaw k fA) (π : SchemeHomOver f fA) :
    kerScheme LA π ⟶ Spec (CommRingCat.of k) :=
  pullback.snd π.1 (LA.one (𝟙 (Spec (CommRingCat.of k)))).1

theorem kerι_comp (LA : RelativeGroupLaw k fA) (π : SchemeHomOver f fA) :
    pullback.fst π.1 (LA.one (𝟙 (Spec (CommRingCat.of k)))).1 ≫ f = kerStr LA π := by
  have h1 : pullback.fst π.1 (LA.one (𝟙 (Spec (CommRingCat.of k)))).1 ≫ f =
      pullback.fst π.1 (LA.one (𝟙 (Spec (CommRingCat.of k)))).1 ≫ π.1 ≫ fA := by rw [π.2]
  rw [h1, pullback.condition_assoc, (LA.one (𝟙 (Spec (CommRingCat.of k)))).2, Category.comp_id]

def kerIncl (LA : RelativeGroupLaw k fA) (π : SchemeHomOver f fA) : SchemeHomOver (kerStr LA π) f :=
  ⟨pullback.fst π.1 (LA.one (𝟙 (Spec (CommRingCat.of k)))).1, kerι_comp LA π⟩

@[local simp]
theorem kerIncl_coe (LA : RelativeGroupLaw k fA) (π : SchemeHomOver f fA) :
    (kerIncl LA π).1 = pullback.fst π.1 (LA.one (𝟙 (Spec (CommRingCat.of k)))).1 :=
  rfl

scoped instance (LA : RelativeGroupLaw k fA) : IsClosedImmersion (LA.one (𝟙 (Spec (CommRingCat.of
    k)))).1 :=
  isClosedImmersion_of_comp_eq_id fA _ (LA.one (𝟙 (Spec (CommRingCat.of k)))).2

scoped instance (LA : RelativeGroupLaw k fA) (π : SchemeHomOver f fA) : IsClosedImmersion (kerIncl
    LA π).1 := by
  rw [kerIncl_coe]; infer_instance

theorem exists_kerLaw (L : RelativeGroupLaw k f) (LA : RelativeGroupLaw k fA) (π : SchemeHomOver f
    fA)
    (hπ : IsHom L LA π) :
    ∃ L₀ : RelativeGroupLaw k (kerStr LA π),
      IsHom L₀ L (kerIncl LA π) ∧ (L.IsCommutative → L₀.IsCommutative) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (y : SchemeHomOver t (kerStr LA π)),
        NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp y (kerIncl LA π)) π =
          LA.one t) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
        NeronModelInfra.schemeHomOverComp x π = LA.one t →
          ∃ y : SchemeHomOver t (kerStr LA π), NeronModelInfra.schemeHomOverComp y (kerIncl LA π) =
              x) := by
  obtain ⟨e, he⟩ :=
    exists_schemeHomOver_pullback_unit_equiv_ker LA π
  have he' : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (y : SchemeHomOver t (kerStr LA
      π)),
      ((e t y : {x : SchemeHomOver t f // _}) : SchemeHomOver t f) =
        NeronModelInfra.schemeHomOverComp y (kerIncl LA π) :=
    fun t y => Subtype.ext (he t y)
  have hnat : ∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
      (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
      (y : SchemeHomOver t (kerStr LA π)),
      ((e t' (GoodReductionJacobian.schemeHomOverComp ψ hψ y) : {x : SchemeHomOver t' f // _}) :
          SchemeHomOver t' f) =
        GoodReductionJacobian.schemeHomOverComp ψ hψ ((e t y : {x : SchemeHomOver t f // _}) :
          SchemeHomOver t f) := by
    intro T T' t t' ψ hψ y
    rw [he', he']
    apply Subtype.ext
    simp only [NeronModelInfra.schemeHomOverComp_coe, GoodReductionJacobian.schemeHomOverComp_coe,
      Category.assoc]
  let L₀ : RelativeGroupLaw k (kerStr LA π) :=
    { mul := fun t y y' => (e t).symm ⟨L.mul t (e t y).1 (e t y').1, by
          rw [hπ, (e t y).2, (e t y').2, LA.one_mul]⟩
      one := fun t => (e t).symm ⟨L.one t, hπ.one t⟩
      inv := fun t y => (e t).symm ⟨L.inv t (e t y).1, by
          let : Group (SchemeHomOver t fA) := LA.pointGroup t
          rw [hπ.inv, (e t y).2]
          exact inv_one⟩
      mul_assoc := fun t x y z => by
        apply (e t).injective
        apply Subtype.ext
        simp only [Equiv.apply_symm_apply]
        exact L.mul_assoc t _ _ _
      one_mul := fun t x => by
        apply (e t).injective
        apply Subtype.ext
        simp only [Equiv.apply_symm_apply]
        exact L.one_mul t _
      mul_one := fun t x => by
        apply (e t).injective
        apply Subtype.ext
        simp only [Equiv.apply_symm_apply]
        exact L.mul_one t _
      inv_mul_cancel := fun t x => by
        apply (e t).injective
        apply Subtype.ext
        simp only [Equiv.apply_symm_apply]
        exact L.inv_mul_cancel t _
      mul_natural := fun t t' ψ hψ x y => by
        apply (e t').injective
        apply Subtype.ext
        rw [hnat]
        simp only [Equiv.apply_symm_apply]
        rw [L.mul_natural t t' ψ hψ, ← hnat t t' ψ hψ x, ← hnat t t' ψ hψ y] }
  refine ⟨L₀, ?_, ?_, ?_, ?_⟩
  · intro T t y y'
    rw [← he', ← he', ← he']
    change ((e t ((e t).symm _) : {x : SchemeHomOver t f // _}) : SchemeHomOver t f) = _
    rw [Equiv.apply_symm_apply]
  · intro hc T t y y'
    apply (e t).injective
    apply Subtype.ext
    change ((e t ((e t).symm _) : {x : SchemeHomOver t f // _}) : SchemeHomOver t f) =
      ((e t ((e t).symm _) : {x : SchemeHomOver t f // _}) : SchemeHomOver t f)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hc t _ _
  · intro T t y
    rw [← he']
    exact (e t y).2
  · intro T t x hx
    exact ⟨(e t).symm ⟨x, hx⟩, by rw [← he', Equiv.apply_symm_apply]⟩

end Kernel

end
end DotTwoMerel.ActualKernelLawDraft

end Src_DotTwoActualKernelLawDraft

section Src_DotTwoChevalleyPort027

section ProofImplementation

open Polynomial
namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace Ideal_exists_isPrime_le_and_le_and_ringKrullDim_quotient_eq_one

universe u v

open Ideal_height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType.P2mDimFormula
  (ringKrullDim_quotient_radical_span_add_one exists_ringKrullDim_eq_natCast)

namespace P2mBertiniHyp

open Ideal

theorem exists_isMaximal_ne (k : Type u) {A : Type v} [Field k] [CommRing A] [IsDomain A] [Algebra
  k A]
    [Algebra.FiniteType k A] (hA : 1 ≤ ringKrullDim A) (m : Ideal A) [hm : m.IsMaximal] :
    ∃ m' : Ideal A, m'.IsMaximal ∧ m' ≠ m := by
  by_contra! h
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k) (B := A)
  have hjac : (⊥ : Ideal A).jacobson = ⊥ :=
    IsJacobsonRing.out ‹_› Ideal.isRadical_bot
  have hle : m ≤ (⊥ : Ideal A).jacobson :=
    le_sInf fun J hJ => le_of_eq (h J hJ.2).symm
  rw [hjac, le_bot_iff] at hle
  subst hle
  have hF : IsField A := (Ring.isField_iff_maximal_bot).mpr hm
  have h0 := ringKrullDim_eq_zero_of_isField hF
  rw [h0] at hA
  exact absurd hA (by decide)

section Main

variable (k : Type u) [Field k] [IsAlgClosed k]

theorem step {A : Type v} [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (hA : 2 ≤ ringKrullDim A) (m₀ m₁ : Ideal A) [m₀.IsMaximal] [m₁.IsMaximal] (hne : m₀ ≠ m₁) :
    ∃ P : Ideal A, P.IsPrime ∧ P ≤ m₀ ∧ P ≤ m₁ ∧ ringKrullDim (A ⧸ P) + 1 = ringKrullDim A := by
  obtain ⟨f, hf₀, hf₁, hf, hprime⟩ :=
    Ideal.exists_mem_and_mem_and_radical_span_singleton_isPrime k hA m₀ m₁ hne
  refine ⟨(Ideal.span {f}).radical, hprime, ?_, ?_,
    ringKrullDim_quotient_radical_span_add_one k m₀ hf hf₀⟩
  · exact (Ideal.IsPrime.radical_le_iff inferInstance).mpr
      ((Ideal.span_singleton_le_iff_mem _).mpr hf₀)
  · exact (Ideal.IsPrime.radical_le_iff inferInstance).mpr
      ((Ideal.span_singleton_le_iff_mem _).mpr hf₁)

theorem comap_mk_le {A : Type v} [CommRing A] {P' n : Ideal A} (h : P' ≤ n)
    {Q : Ideal (A ⧸ P')} (hQ : Q ≤ n.map (Ideal.Quotient.mk P')) :
    Q.comap (Ideal.Quotient.mk P') ≤ n := by
  calc Q.comap (Ideal.Quotient.mk P')
      ≤ (n.map (Ideal.Quotient.mk P')).comap (Ideal.Quotient.mk P') := Ideal.comap_mono hQ
    _ = n ⊔ Ideal.comap (Ideal.Quotient.mk P') ⊥ :=
        Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective _
    _ = n := by
        refine sup_eq_left.mpr ?_
        rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
        exact h

theorem ringKrullDim_quotient_comap_mk {A : Type v} [CommRing A] (P' : Ideal A)
    (Q : Ideal (A ⧸ P')) :
    ringKrullDim (A ⧸ Q.comap (Ideal.Quotient.mk P')) = ringKrullDim ((A ⧸ P') ⧸ Q) := by
  let g : A →+* (A ⧸ P') ⧸ Q := (Ideal.Quotient.mk Q).comp (Ideal.Quotient.mk P')
  have hg : Function.Surjective g :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hker : RingHom.ker g = Q.comap (Ideal.Quotient.mk P') := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]
  rw [← hker]
  exact ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hg)

theorem main : ∀ (n : ℕ) {A : Type v} [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k
  A],
    ringKrullDim A = n → 1 ≤ n → ∀ (m₀ m₁ : Ideal A) [m₀.IsMaximal] [m₁.IsMaximal],
      ∃ P : Ideal A, P.IsPrime ∧ P ≤ m₀ ∧ P ≤ m₁ ∧ ringKrullDim (A ⧸ P) = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A _ _ _ _ hdim hn m₀ m₁ _ _
  by_cases h1 : n = 1
  · subst h1
    refine ⟨⊥, Ideal.isPrime_bot, bot_le, bot_le, ?_⟩
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)]
    exact hdim
  have hn2 : 2 ≤ n := by omega
  have hA2 : (2 : WithBot ℕ∞) ≤ ringKrullDim A := by rw [hdim]; exact_mod_cast hn2
  have hA1 : (1 : WithBot ℕ∞) ≤ ringKrullDim A := le_trans (by decide) hA2
  have key : ∀ (n₀ n₁ : Ideal A) [n₀.IsMaximal] [n₁.IsMaximal], n₀ ≠ n₁ →
      ∃ P : Ideal A, P.IsPrime ∧ P ≤ n₀ ∧ P ≤ n₁ ∧ ringKrullDim (A ⧸ P) = 1 := by
    intro n₀ n₁ _ _ hne
    obtain ⟨P', hP', h0, h1', hdimP'⟩ := step k hA2 n₀ n₁ hne
    have := hP'
    have hq : ringKrullDim (A ⧸ P') = (n - 1 : ℕ) := by
      obtain ⟨d, hd⟩ := exists_ringKrullDim_eq_natCast k (A ⧸ P')
      rw [hdim, hd] at hdimP'
      have hdn : d + 1 = n := by exact_mod_cast hdimP'
      rw [hd]
      have : d = n - 1 := by omega
      rw [this]
    have hM0 : (n₀.map (Ideal.Quotient.mk P')).IsMaximal :=
      Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact h0)
    have hM1 : (n₁.map (Ideal.Quotient.mk P')).IsMaximal :=
      Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact h1')
    obtain ⟨Q, hQ, hQ0, hQ1, hQdim⟩ := ih (n - 1) (by omega) hq (by omega)
      (n₀.map (Ideal.Quotient.mk P')) (n₁.map (Ideal.Quotient.mk P'))
    have := hQ
    refine ⟨Q.comap (Ideal.Quotient.mk P'), Ideal.comap_isPrime _ Q, comap_mk_le h0 hQ0,
      comap_mk_le h1' hQ1, ?_⟩
    rw [ringKrullDim_quotient_comap_mk, hQdim]
  by_cases heq : m₀ = m₁
  · subst heq
    obtain ⟨m₂, hm₂, hne⟩ := exists_isMaximal_ne k hA1 m₀
    have := hm₂
    obtain ⟨P, hP, hP0, -, hd⟩ := key m₀ m₂ hne.symm
    exact ⟨P, hP, hP0, hP0, hd⟩
  · exact key m₀ m₁ heq

end Main

end P2mBertiniHyp

end Ideal_exists_isPrime_le_and_le_and_ringKrullDim_quotient_eq_one
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Ideal_exists_isPrime_le_and_le_and_ringKrullDim_quotient_eq_one
universe u v
open Ideal_height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType.P2mDimFormula
  (ringKrullDim_quotient_radical_span_add_one exists_ringKrullDim_eq_natCast)
theorem Ideal.exists_isPrime_le_and_le_and_ringKrullDim_quotient_eq_one
    (k : Type u) [Field k] [IsAlgClosed k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hA : 1 ≤ ringKrullDim A)
    (m₀ m₁ : Ideal A) [m₀.IsMaximal] [m₁.IsMaximal] :
    ∃ P : Ideal A, P.IsPrime ∧ P ≤ m₀ ∧ P ≤ m₁ ∧ ringKrullDim (A ⧸ P) = 1 := by
  obtain ⟨n, hn⟩ := exists_ringKrullDim_eq_natCast k A
  have h1 : 1 ≤ n := by
    rw [hn] at hA
    exact_mod_cast hA
  exact P2mBertiniHyp.main k n hn h1 m₀ m₁
end
end ProofImplementation

end Src_DotTwoChevalleyPort027

section Src_DotTwoMultiplicationFiniteReceiverDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra TopologicalSpace
open scoped CategoryTheory.MonObj

namespace DotTwoMerel.MultiplicationFiniteReceiverDraft

noncomputable section

universe u

theorem relative_dim_zero_of_nsmul_identically_unit
    {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [CharP k p] [Fact p.Prime]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)} [IsProper f] [IsIntegral X]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    (d n : ℕ) [SmoothOfRelativeDimension d f] (hdim : topologicalKrullDim X = d)
    (hn : n ≠ 0)
    (hz : L.nsmul f n RelativeGroupLaw.idPoint = L.one f) : d = 0 := by
  by_contra hd
  have : Smooth f := SmoothOfRelativeDimension.smooth d f
  have : GeometricallyIntegral f := geometricallyIntegral_of_isAlgClosed f
  let _ : IsProper (Over.mk f).hom := inferInstanceAs (IsProper f)
  let _ : GeometricallyConnected (Over.mk f).hom :=
    GeometricallyIrreducible.geometricallyConnected f
  let _ : GeometricallyReduced (Over.mk f).hom := inferInstanceAs (GeometricallyReduced f)
  let _ : IsIntegral (Over.mk f).left := inferInstanceAs (IsIntegral X)
  let G := MultiplicationNonzeroDraft.ofRelativeLaw L hc
  let _ := G.group (Over.mk f)
  let _ : GrpObj (Over.mk f) := L.grpObjOverMk
  have hneq := MultiplicationNonzeroDraft.positive_dim_nsmul_ne_zero p G hdim
    (Nat.pos_of_ne_zero hd) hn
  apply hneq
  apply (overHomEquivSchemeHomOver (Over.mk f) f).injective
  rw [MultiplicationNonzeroDraft.relative_mul_comparison L hc n, hz]
  exact (L.overHomEquivSchemeHomOver_one (Over.mk f)).symm

theorem relative_dim_zero_of_closed_subgroup_in_kernel
    {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [CharP k p] [Fact p.Prime]
    {A X : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)}
    {fX : X ⟶ Spec (CommRingCat.of k)} [IsProper fX] [IsIntegral X]
    (L : RelativeGroupLaw k f) (LX : RelativeGroupLaw k fX) (hcX : LX.IsCommutative)
    (i : SchemeHomOver fX f) [Mono i.1]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t fX),
      schemeHomOverComp (LX.mul t x y) i =
        L.mul t (schemeHomOverComp x i) (schemeHomOverComp y i))
    (d n : ℕ) [SmoothOfRelativeDimension d fX] (hdim : topologicalKrullDim X = d)
    (hn : n ≠ 0) (hK : i.1 ≫ L.schemeNsmul n = (L.one fX).1) : d = 0 := by
  have h := LX.schemeNsmul_comp_eq_comp_schemeNsmul_of_hom L i hi
  apply relative_dim_zero_of_nsmul_identically_unit p LX hcX d n hdim hn
  apply Subtype.ext
  apply (cancel_mono i.1).mp
  have he : (LX.one fX).1 ≫ i.1 = (L.one fX).1 := congrArg Subtype.val (h.1 fX)
  change LX.schemeNsmul n ≫ i.1 = (LX.one fX).1 ≫ i.1
  rw [h.2.2 n, hK, he]

theorem finite_over_algClosed_of_finite_rational_points
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    [Finite (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)] : IsFinite f := by
  let _ : Finite (closedPoints X) := Finite.of_equiv _ (pointEquivClosedPoint f)
  let _ := LocallyOfFiniteType.jacobsonSpace f
  let _ : DiscreteTopology X := JacobsonSpace.discreteTopology (Set.toFinite _)
  let _ := QuasiCompact.compactSpace_of_compactSpace f
  let _ : Finite X := Finite.of_finite_univ
    (isCompact_univ.finite (isDiscrete_univ_iff.mpr inferInstance))
  let _ : LocallyQuasiFinite f :=
    LocallyQuasiFinite.of_finite_preimage_singleton f (fun _ => Set.toFinite _)
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

theorem finite_rational_points_of_finite_connected_piece_cover
    {k : Type u} [Field k] [IsAlgClosed k] {X N : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of k)} {fN : N ⟶ Spec (CommRingCat.of k)}
    (L : RelativeGroupLaw k f) (i : SchemeHomOver fN f)
    [IsFinite fN]
    (S : Set (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)) (hS : S.Finite)
    (hcov : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      ∃ s ∈ S, ∃ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) fN,
        x = L.mul _ s (schemeHomOverComp y i)) :
    Finite (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) := by
  let _ : Finite S := hS.to_subtype
  have hAll : (fN ⁻¹' {IsLocalRing.closedPoint k}) = (Set.univ : Set N) := by
    ext x
    exact ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
  have hN : (Set.univ : Set N).Finite :=
    hAll ▸ fN.finite_preimage_singleton (IsLocalRing.closedPoint k)
  let _ : Finite N := Finite.of_finite_univ hN
  let _ : Finite (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) fN) :=
    Finite.of_injective _ (pointEquivClosedPoint fN).injective
  exact Finite.of_surjective
    (fun a : S × SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) fN =>
      L.mul _ a.1.1 (schemeHomOverComp a.2 i))
    (fun x => by
      obtain ⟨s, hs, y, he⟩ := hcov x
      exact ⟨(⟨s, hs⟩, y), he.symm⟩)

theorem finite_actual_multiplication_kernel_from_cover
    {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [CharP k p] [Fact p.Prime]
    {A N : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} [IsProper f]
    (L : RelativeGroupLaw k f) (n : ℕ) (hn : n ≠ 0)
    (LK : RelativeGroupLaw k (L.schemeKerStr n))
    (i : N ⟶ L.schemeKer n) [IsClosedImmersion i]
    (LN : RelativeGroupLaw k (i ≫ L.schemeKerStr n)) (hc : LN.IsCommutative)
    [IsIntegral N] (d : ℕ) [SmoothOfRelativeDimension d (i ≫ L.schemeKerStr n)]
    (hN : topologicalKrullDim N = d)
    (j : SchemeHomOver (i ≫ L.schemeKerStr n) f)
    (hj : j.1 = i ≫ pullback.fst (L.schemeNsmul n) (L.one (𝟙 _)).1)
    (hjhom : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
      (x y : SchemeHomOver t (i ≫ L.schemeKerStr n)),
      schemeHomOverComp (LN.mul t x y) j =
        L.mul t (schemeHomOverComp x j) (schemeHomOverComp y j))
    (S : Set (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (L.schemeKerStr n)))
    (hS : S.Finite)
    (hcov : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (L.schemeKerStr n),
      ∃ s ∈ S, ∃ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ L.schemeKerStr n),
        x = LK.mul _ s (schemeHomOverComp y ⟨i, rfl⟩)) :
    IsFinite (L.schemeKerStr n) := by
  let e := (L.one (𝟙 (Spec (CommRingCat.of k)))).1
  have he : e ≫ f = 𝟙 _ := (L.one (𝟙 _)).2
  let _ : IsClosedImmersion e := isClosedImmersion_of_comp_eq_id _ _ he
  let _ : IsProper (L.schemeNsmul n ≫ f) := by
    rw [L.schemeNsmul_over]
    infer_instance
  let _ : IsProper (L.schemeNsmul n) := IsProper.of_comp _ f
  let _ : IsProper (L.schemeKerStr n) := inferInstance
  let _ : IsProper (i ≫ L.schemeKerStr n) := inferInstance
  let _ : IsClosedImmersion j.1 := by
    rw [hj]
    exact IsClosedImmersion.comp i (pullback.fst (L.schemeNsmul n) e)
  have h1 : j.1 ≫ L.schemeNsmul n = (i ≫ L.schemeKerStr n) ≫ e := by
    simpa only [hj, Category.assoc] using
      (congrArg (fun z => i ≫ z) (pullback.condition
        (f := L.schemeNsmul n) (g := e)))
  have h2 : (i ≫ L.schemeKerStr n) ≫ e = (L.one (i ≫ L.schemeKerStr n)).1 := by
    have h := L.one_natural (𝟙 _) (i ≫ L.schemeKerStr n) (i ≫ L.schemeKerStr n)
      (Category.comp_id _)
    exact congrArg Subtype.val h
  have hd := relative_dim_zero_of_closed_subgroup_in_kernel p L LN hc j hjhom
    d n hN hn (h1.trans h2)
  subst d
  let _ : IsFinite (i ≫ L.schemeKerStr n) :=
    IsFinite.of_smoothOfRelativeDimension_zero_of_field _
  let _ : Finite (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (L.schemeKerStr n)) :=
    finite_rational_points_of_finite_connected_piece_cover LK ⟨i, rfl⟩ S hS hcov
  exact finite_over_algClosed_of_finite_rational_points (L.schemeKerStr n)

theorem finite_endomorphism_surjective
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (d : ℕ) [SmoothOfRelativeDimension d f] [IsIntegral X]
    (hdim : topologicalKrullDim X = d) (v : X ⟶ X) [IsFinite v] :
    Surjective v := by
  let _ : IsFinite (v.toImage ≫ v.imageι) := by
    simpa only [Scheme.Hom.toImage_imageι] using (inferInstance : IsFinite v)
  let _ : IsFinite v.toImage := IsFinite.of_comp v.toImage v.imageι
  let _ : Surjective v.toImage := ⟨by
    rw [← Set.range_eq_univ, ← v.toImage.denseRange.closure_eq]
    exact (v.toImage.isClosedMap.isClosed_range).closure_eq.symm⟩
  have hI : topologicalKrullDim v.image = d :=
    (RosenlichtSliceDraft.dim_eq_of_finite_surjective v.toImage).symm.trans hdim
  have hr : Set.range v.imageι = Set.univ := by
    by_contra h
    exact (Nat.lt_irrefl d)
      (RosenlichtSliceDraft.strict_dim_of_proper_closed_range f d d v.imageι h hI)
  have hsI : Function.Surjective v.imageι := Set.range_eq_univ.mp hr
  refine ⟨fun y => ?_⟩
  obtain ⟨x, hx⟩ := hsI.comp v.toImage.surjective y
  change v.imageι (v.toImage x) = y at hx
  rw [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι] at hx
  exact ⟨x, hx⟩

end
end DotTwoMerel.MultiplicationFiniteReceiverDraft

end Src_DotTwoMultiplicationFiniteReceiverDraft

section Src_DotTwoNeronPort161

section ProofImplementation

namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_sheafify_mu_app_tensorSections

universe u

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry

local instance presheafSectionsModule {X : Scheme.{u}}
    (P : X.PresheafOfModules) (U : X.Opens) :
    Module Γ(X, U) (P.obj (Opposite.op U)) :=
  (P.obj (Opposite.op U)).isModule

noncomputable section

namespace AlgebraicGeometry
end AlgebraicGeometry
end
end Scheme_Modules_sheafify_mu_app_tensorSections
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_sheafify_mu_app_tensorSections
universe u
local instance presheafSectionsModule_s2r1 {X : Scheme.{u}}
    (P : X.PresheafOfModules) (U : X.Opens) :
    Module Γ(X, U) (P.obj (Opposite.op U)) :=
  (P.obj (Opposite.op U)).isModule
noncomputable section
namespace AlgebraicGeometry
namespace Scheme
end Scheme
end AlgebraicGeometry
end
end Scheme_Modules_sheafify_mu_app_tensorSections
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_sheafify_mu_app_tensorSections
universe u
local instance presheafSectionsModule_s2r2 {X : Scheme.{u}}
    (P : X.PresheafOfModules) (U : X.Opens) :
    Module Γ(X, U) (P.obj (Opposite.op U)) :=
  (P.obj (Opposite.op U)).isModule
noncomputable section
namespace AlgebraicGeometry
namespace Scheme
namespace Modules
end Modules
end Scheme
end AlgebraicGeometry
end
end Scheme_Modules_sheafify_mu_app_tensorSections
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_sheafify_mu_app_tensorSections
universe u
local instance presheafSectionsModule_s2r3 {X : Scheme.{u}}
    (P : X.PresheafOfModules) (U : X.Opens) :
    Module Γ(X, U) (P.obj (Opposite.op U)) :=
  (P.obj (Opposite.op U)).isModule
noncomputable section
namespace AlgebraicGeometry
namespace Scheme
namespace Modules

namespace SheafifyMu

open CategoryTheory
open CategoryTheory.MonoidalCategory
open Opposite
open TensorProduct

variable {X : Scheme.{u}}

abbrev ι (X : Scheme.{u}) : X.Modules ⥤ X.PresheafOfModules :=
  SheafOfModules.toPMod X.sheaf.obj X.ringCatSheaf.property

abbrev adj (X : Scheme.{u}) : Modules.sheafify X ⊣ ι X :=
  SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property

variable (L M : X.Modules)

def sheafifyTensorIso : (Modules.sheafify X).obj ((ι X).obj L ⊗ (ι X).obj M) ≅ L ⊗ M :=
  (Functor.Monoidal.μIso (Modules.sheafify X) ((ι X).obj L) ((ι X).obj M)).symm ≪≫
    (SheafOfModules.sheafifyCounitIso X.sheaf.obj X.ringCatSheaf.property L ⊗ᵢ
        SheafOfModules.sheafifyCounitIso X.sheaf.obj X.ringCatSheaf.property M)

variable {L M}

lemma tensorSections_eq {U : X.Opens} (s : Γ(L, U)) (t : Γ(M, U)) :
    Modules.tensorSections s t = (sheafifyTensorIso L M).hom.val.app (op U)
      (((adj X).unit.app ((ι X).obj L ⊗ (ι X).obj M)).app (op U)
        ((s : L.val.obj (op U)) ⊗ₜ[Γ(X, U)] (t : M.val.obj (op U)))) := rfl

lemma sheafify_map_val_app_unit {P P' : X.PresheafOfModules} (g : P ⟶ P') (V : (X.Opens)ᵒᵖ) (z :
  P.obj V) :
    (((Modules.sheafify X).map g).val.app V) (((adj X).unit.app P).app V z) =
      ((adj X).unit.app P').app V (g.app V z) := by
  have h := (adj X).unit.naturality g
  exact ((congrArg (fun zq => zq.app V z) h.symm) :)

lemma map_tensorHom_unit_comp (P Q : X.PresheafOfModules) :
    (Modules.sheafify X).map ((adj X).unit.app P ⊗ₘ (adj X).unit.app Q) ≫
      (sheafifyTensorIso ((Modules.sheafify X).obj P) ((Modules.sheafify X).obj Q)).hom ≫
        Functor.LaxMonoidal.μ (Modules.sheafify X) P Q = 𝟙 _ := by
  have hP : (Modules.sheafify X).map ((adj X).unit.app P) ≫ (adj X).counit.app ((Modules.sheafify
      X).obj P) =
      𝟙 _ := (adj X).left_triangle_components P
  have hQ : (Modules.sheafify X).map ((adj X).unit.app Q) ≫ (adj X).counit.app ((Modules.sheafify
      X).obj Q) =
      𝟙 _ := (adj X).left_triangle_components Q
  let F : X.PresheafOfModules ⥤ X.Modules := Modules.sheafify X
  change F.map ((adj X).unit.app P ⊗ₘ (adj X).unit.app Q) ≫
    (Functor.OplaxMonoidal.δ F ((ι X).obj (F.obj P)) ((ι X).obj (F.obj Q)) ≫
      ((adj X).counit.app (F.obj P) ⊗ₘ (adj X).counit.app (F.obj Q))) ≫
        Functor.LaxMonoidal.μ F P Q = 𝟙 (F.obj (P ⊗ Q))
  simp only [← Category.assoc]
  erw [← Functor.OplaxMonoidal.δ_natural (Modules.sheafify X) ((adj X).unit.app P) ((adj X).unit.app
      Q)]
  rw [Category.assoc (Functor.OplaxMonoidal.δ (Modules.sheafify X) _ _)]
  erw [MonoidalCategory.tensorHom_comp_tensorHom, hP, hQ]
  erw [MonoidalCategory.id_tensorHom_id, Category.comp_id]
  exact Functor.Monoidal.δ_μ _ _ _

theorem sheafify_μ_app_tensorSections (P Q : X.PresheafOfModules) {U : X.Opens}
    (x : P.obj (op U)) (y : Q.obj (op U)) :
    (Functor.LaxMonoidal.μ (Modules.sheafify X) P Q).app U
      (Modules.tensorSections (L := (Modules.sheafify X).obj P) (M := (Modules.sheafify X).obj Q)
        (((adj X).unit.app P).app (op U) x) (((adj X).unit.app Q).app (op U) y)) =
    ((adj X).unit.app (P ⊗ Q)).app (op U) (x ⊗ₜ[Γ(X, U)] y) := by
  have H := (congrArg (fun zq => zq.val.app (op U)
    (((adj X).unit.app (P ⊗ Q)).app (op U) (x ⊗ₜ[Γ(X, U)] y))) (map_tensorHom_unit_comp P Q))
  have h1 := (sheafify_map_val_app_unit ((adj X).unit.app P ⊗ₘ (adj X).unit.app Q) (op U)
      (x ⊗ₜ[Γ(X, U)] y)).trans
    (congrArg (((adj X).unit.app ((ι X).obj ((Modules.sheafify X).obj P) ⊗
        (ι X).obj ((Modules.sheafify X).obj Q))).app (op U))
      (ModuleCat.MonoidalCategory.tensorHom_tmul (R := Γ(X, U)) (((adj X).unit.app P).app (op U))
        (((adj X).unit.app Q).app (op U)) x y))
  exact (congrArg (fun z => (Functor.LaxMonoidal.μ (Modules.sheafify X) P Q).val.app (op U)
    ((sheafifyTensorIso ((Modules.sheafify X).obj P) ((Modules.sheafify X).obj Q)).hom.val.app (op
        U) z))
      h1).symm.trans H

end SheafifyMu
end Modules
end Scheme
end AlgebraicGeometry
end
end Scheme_Modules_sheafify_mu_app_tensorSections
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_sheafify_mu_app_tensorSections
universe u
local instance presheafSectionsModule_s2r4 {X : Scheme.{u}}
    (P : X.PresheafOfModules) (U : X.Opens) :
    Module Γ(X, U) (P.obj (Opposite.op U)) :=
  (P.obj (Opposite.op U)).isModule
noncomputable section
namespace AlgebraicGeometry
namespace Scheme
namespace Modules

end Modules
end Scheme
end AlgebraicGeometry
end
end Scheme_Modules_sheafify_mu_app_tensorSections
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_sheafify_mu_app_tensorSections
universe u
local instance presheafSectionsModule_s2r5 {X : Scheme.{u}}
    (P : X.PresheafOfModules) (U : X.Opens) :
    Module Γ(X, U) (P.obj (Opposite.op U)) :=
  (P.obj (Opposite.op U)).isModule
noncomputable section

end

end Scheme_Modules_sheafify_mu_app_tensorSections
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
end ProofImplementation

section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open AlgebraicCurves
open AlgebraicCurves.Geometry
open AlgebraicCurves.Geometry.Sheaves
open AlgebraicCurves.Geometry.Sheaves.Proofs
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_sheafify_mu_app_tensorSections
universe u
local instance presheafSectionsModule_s2r5_s2d1 {X : Scheme.{u}}
    (P : X.PresheafOfModules) (U : X.Opens) :
    Module Γ(X, U) (P.obj (Opposite.op U)) :=
  (P.obj (Opposite.op U)).isModule
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
    AlgebraicGeometry AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules
    TensorProduct in
theorem AlgebraicGeometry.Scheme.Modules.sheafify_mu_app_tensorSections {X :
  AlgebraicGeometry.Scheme.{u}} (P Q : X.PresheafOfModules) {U : X.Opens}
    (x : P.obj (Opposite.op U)) (y : Q.obj (Opposite.op U)) :
    (Functor.LaxMonoidal.μ (AlgebraicGeometry.Scheme.Modules.sheafify X) P Q).app U
      (AlgebraicGeometry.Scheme.Modules.tensorSections
        (L := (AlgebraicGeometry.Scheme.Modules.sheafify X).obj P)
        (M := (AlgebraicGeometry.Scheme.Modules.sheafify X).obj Q)
        (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app P).app
            (Opposite.op U) x)
        (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app Q).app
            (Opposite.op U) y)) =
    ((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app (P ⊗ Q)).app
        (Opposite.op U)
      (x ⊗ₜ[Γ(X, U)] y) :=
  SheafifyMu.sheafify_μ_app_tensorSections P Q x y

end

end Src_DotTwoNeronPort161

section Src_DotTwoNeronPort162

section ProofImplementation

namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_tensorHom_app_tensorSections

universe u

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry

local instance presheafSectionsModule {X : Scheme.{u}}
    (P : X.PresheafOfModules) (U : X.Opens) :
    Module Γ(X, U) (P.obj (Opposite.op U)) :=
  (P.obj (Opposite.op U)).isModule

noncomputable section

namespace AlgebraicGeometry
end AlgebraicGeometry
end
end Scheme_Modules_tensorHom_app_tensorSections
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_tensorHom_app_tensorSections
universe u
local instance presheafSectionsModule_s2r1 {X : Scheme.{u}}
    (P : X.PresheafOfModules) (U : X.Opens) :
    Module Γ(X, U) (P.obj (Opposite.op U)) :=
  (P.obj (Opposite.op U)).isModule
noncomputable section
namespace AlgebraicGeometry
namespace Scheme
end Scheme
end AlgebraicGeometry
end
end Scheme_Modules_tensorHom_app_tensorSections
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_tensorHom_app_tensorSections
universe u
local instance presheafSectionsModule_s2r2 {X : Scheme.{u}}
    (P : X.PresheafOfModules) (U : X.Opens) :
    Module Γ(X, U) (P.obj (Opposite.op U)) :=
  (P.obj (Opposite.op U)).isModule
noncomputable section
namespace AlgebraicGeometry
namespace Scheme
namespace Modules
end Modules
end Scheme
end AlgebraicGeometry
end
end Scheme_Modules_tensorHom_app_tensorSections
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_tensorHom_app_tensorSections
universe u
local instance presheafSectionsModule_s2r3 {X : Scheme.{u}}
    (P : X.PresheafOfModules) (U : X.Opens) :
    Module Γ(X, U) (P.obj (Opposite.op U)) :=
  (P.obj (Opposite.op U)).isModule
noncomputable section
namespace AlgebraicGeometry
namespace Scheme
namespace Modules

namespace TensorHomSections

open Opposite TensorProduct

variable {X : Scheme.{u}} {L L' M M' : X.Modules}

abbrev ι (X : Scheme.{u}) : X.Modules ⥤ X.PresheafOfModules :=
  SheafOfModules.toPMod X.sheaf.obj X.ringCatSheaf.property

abbrev adj (X : Scheme.{u}) : Modules.sheafify X ⊣ ι X :=
  SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property

variable (L M)

def sheafifyTensorIso : (Modules.sheafify X).obj ((ι X).obj L ⊗ (ι X).obj M) ≅ L ⊗ M :=
  (Functor.Monoidal.μIso (Modules.sheafify X) ((ι X).obj L) ((ι X).obj M)).symm ≪≫
    (SheafOfModules.sheafifyCounitIso X.sheaf.obj X.ringCatSheaf.property L ⊗ᵢ
        SheafOfModules.sheafifyCounitIso X.sheaf.obj X.ringCatSheaf.property M)

variable {L M}

lemma sheafifyTensorIso_hom_naturality (f : L ⟶ L') (g : M ⟶ M') :
    (Modules.sheafify X).map ((ι X).map f ⊗ₘ (ι X).map g) ≫ (sheafifyTensorIso L' M').hom =
      (sheafifyTensorIso L M).hom ≫ (f ⊗ₘ g) := by
  let F : X.PresheafOfModules ⥤ X.Modules := Modules.sheafify X
  change F.map ((ι X).map f ⊗ₘ (ι X).map g) ≫
      Functor.OplaxMonoidal.δ F ((ι X).obj L') ((ι X).obj M') ≫
        ((adj X).counit.app L' ⊗ₘ (adj X).counit.app M') =
    (Functor.OplaxMonoidal.δ F ((ι X).obj L) ((ι X).obj M) ≫
      ((adj X).counit.app L ⊗ₘ (adj X).counit.app M)) ≫ (f ⊗ₘ g)
  rw [← Category.assoc, ← Functor.OplaxMonoidal.δ_natural F ((ι X).map f) ((ι X).map g),
    Category.assoc, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom]
  erw [(adj X).counit.naturality f, (adj X).counit.naturality g]
  rfl

lemma tensorSections_eq {U : X.Opens} (s : Γ(L, U)) (t : Γ(M, U)) :
    Modules.tensorSections s t = (sheafifyTensorIso L M).hom.val.app (op U)
      (((adj X).unit.app ((ι X).obj L ⊗ (ι X).obj M)).app (op U)
        ((s : L.val.obj (op U)) ⊗ₜ[Γ(X, U)] (t : M.val.obj (op U)))) := rfl

lemma sheafify_map_val_app_unit {P P' : X.PresheafOfModules} (g : P ⟶ P') (V : (X.Opens)ᵒᵖ) (z :
  P.obj V) :
    (((Modules.sheafify X).map g).val.app V) (((adj X).unit.app P).app V z) =
      ((adj X).unit.app P').app V (g.app V z) := by
  have h := (adj X).unit.naturality g
  exact ((congrArg (fun zq => zq.app V z) h.symm) :)

theorem tensorHom_app_tensorSections (φ : L ⟶ L') (ψ : M ⟶ M') {U : X.Opens} (s : Γ(L, U)) (t : Γ(M,
  U)) :
    (φ ⊗ₘ ψ).app U (Modules.tensorSections s t) = Modules.tensorSections (φ.app U s) (ψ.app U t) :=
        by
  have h := (congrArg (fun zq => zq.val.app (op U)
    (((adj X).unit.app ((ι X).obj L ⊗ (ι X).obj M)).app (op U)
      ((s : L.val.obj (op U)) ⊗ₜ[Γ(X, U)] (t : M.val.obj (op U))))) (sheafifyTensorIso_hom_naturality φ ψ))
  have h' : (sheafifyTensorIso L' M').hom.val.app (op U)
      (((Modules.sheafify X).map ((ι X).map φ ⊗ₘ (ι X).map ψ)).val.app (op U)
        (((adj X).unit.app ((ι X).obj L ⊗ (ι X).obj M)).app (op U)
          ((s : L.val.obj (op U)) ⊗ₜ[Γ(X, U)] (t : M.val.obj (op U))))) =
      (φ ⊗ₘ ψ).val.app (op U) ((sheafifyTensorIso L M).hom.val.app (op U)
        (((adj X).unit.app ((ι X).obj L ⊗ (ι X).obj M)).app (op U)
          ((s : L.val.obj (op U)) ⊗ₜ[Γ(X, U)] (t : M.val.obj (op U))))) := h
  rw [tensorSections_eq, tensorSections_eq]
  change (φ ⊗ₘ ψ).val.app (op U) ((sheafifyTensorIso L M).hom.val.app (op U)
    (((adj X).unit.app ((ι X).obj L ⊗ (ι X).obj M)).app (op U)
      ((s : L.val.obj (op U)) ⊗ₜ[Γ(X, U)] (t : M.val.obj (op U))))) = _
  rw [← h']
  erw [sheafify_map_val_app_unit ((ι X).map φ ⊗ₘ (ι X).map ψ) (op U)]
  congr 1

end TensorHomSections

end Modules
end Scheme
end AlgebraicGeometry
end
end Scheme_Modules_tensorHom_app_tensorSections
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_tensorHom_app_tensorSections
universe u
local instance presheafSectionsModule_s2r4 {X : Scheme.{u}}
    (P : X.PresheafOfModules) (U : X.Opens) :
    Module Γ(X, U) (P.obj (Opposite.op U)) :=
  (P.obj (Opposite.op U)).isModule
noncomputable section

end

end Scheme_Modules_tensorHom_app_tensorSections
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
end ProofImplementation

section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open AlgebraicCurves
open AlgebraicCurves.Geometry
open AlgebraicCurves.Geometry.Sheaves
open AlgebraicCurves.Geometry.Sheaves.Proofs
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_tensorHom_app_tensorSections
universe u
local instance presheafSectionsModule_s2r4_s2d2 {X : Scheme.{u}}
    (P : X.PresheafOfModules) (U : X.Opens) :
    Module Γ(X, U) (P.obj (Opposite.op U)) :=
  (P.obj (Opposite.op U)).isModule
open AlgebraicGeometry AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
    AlgebraicGeometry.Scheme.Modules in
theorem AlgebraicGeometry.Scheme.Modules.tensorHom_app_tensorSections {X :
  AlgebraicGeometry.Scheme.{u}} {L L' M M' : X.Modules} (φ : L ⟶ L') (ψ : M ⟶ M') {U : X.Opens}
    (s : Γ(L, U)) (t : Γ(M, U)) :
    (φ ⊗ₘ ψ).app U (AlgebraicGeometry.Scheme.Modules.tensorSections s t) =
      AlgebraicGeometry.Scheme.Modules.tensorSections (φ.app U s) (ψ.app U t) :=
  TensorHomSections.tensorHom_app_tensorSections φ ψ s t

end

end Src_DotTwoNeronPort162

section Src_DotTwoNeronPort166

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.SheafifiedExteriorFrame

universe u

open CategoryTheory
open AlgebraicGeometry
open Opposite

open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
namespace AlgebraicGeometry
namespace Scheme
namespace Modules
namespace Ws31H1

open CategoryTheory
open Opposite
open TopologicalSpace

section ModuleLevel

open Set Set.powersetCard

noncomputable abbrev uniquePowersetCardFin (n : ℕ) : Unique (Set.powersetCard (Fin n) n)
  where
  default := Set.powersetCard.ofCard (n := n) (s := (Finset.univ : Finset (Fin n)))
    (by rw [Finset.card_univ, Fintype.card_fin])
  uniq s := Subtype.ext (Finset.eq_univ_of_card _ (by
    rw [Fintype.card_fin]; exact Set.powersetCard.card_eq s))

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M] {n : ℕ}

lemma exists_basis_exteriorPower_top (b : Module.Basis (Fin n) A M) :
    ∃ B : Module.Basis (Set.powersetCard (Fin n) n) A (⋀[A]^n M), ∀ s, B s = exteriorPower.ιMulti
      A n b := by
  let := uniquePowersetCardFin n
  let φ : Fin n ↪o Fin n := ofFinEmbEquiv.symm (default : Set.powersetCard (Fin n) n)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective φ (Finite.injective_iff_bijective.1 φ.injective)
  refine ⟨(b.reindex σ).exteriorPower n, fun s => ?_⟩
  rw [Subsingleton.elim s default, exteriorPower.basis_apply]
  change exteriorPower.ιMulti A n ((b.reindex σ) ∘ σ) = _
  congr 1
  funext i
  simp only [Function.comp_apply, Module.Basis.reindex_apply, Equiv.symm_apply_apply]

lemma exists_eq_smul_ιMulti (b : Module.Basis (Fin n) A M) (x : ⋀[A]^n M) :
    ∃ r : A, x = r • exteriorPower.ιMulti A n b := by
  let := uniquePowersetCardFin n
  obtain ⟨B, hB⟩ := exists_basis_exteriorPower_top b
  refine ⟨B.repr x default, ?_⟩
  conv_lhs => rw [← B.sum_repr x]
  rw [Fintype.sum_unique, hB]

lemma smul_ιMulti_injective (b : Module.Basis (Fin n) A M) :
    Function.Injective fun r : A => r • exteriorPower.ιMulti A n b := by
  let := uniquePowersetCardFin n
  obtain ⟨B, hB⟩ := exists_basis_exteriorPower_top b
  intro r r' h
  have h' := congrArg (fun y => B.repr y default) h
  simp only [← hB default] at h'
  simpa [Module.Basis.repr_self] using h'

end ModuleLevel

variable {X : Scheme.{u}} (n : ℕ)

noncomputable abbrev pre (M : X.Modules) : X.PresheafOfModules :=
  (presheafExteriorPower X n).obj M.val

noncomputable def toSh (M : X.Modules) (W : X.Opens) :
    (⋀[Γ(X, W)]^n Γ(M, W)) → Γ(det n M, W) :=
  fun w => ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (pre n
    M)).app
    (op W) (show (pre n M).obj (op W) from w)

lemma toSh_add (M : X.Modules) (W : X.Opens) (w w' : ⋀[Γ(X, W)]^n Γ(M, W)) :
    toSh n M W (w + w') = toSh n M W w + toSh n M W w' :=
  map_add (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (pre n
    M)).app
    (op W)).hom _ _

lemma toSh_zero (M : X.Modules) (W : X.Opens) : toSh n M W 0 = 0 :=
  map_zero (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (pre n
    M)).app
    (op W)).hom

lemma toSh_smul (M : X.Modules) (W : X.Opens) (r : Γ(X, W)) (w : ⋀[Γ(X, W)]^n Γ(M, W)) :
    toSh n M W (r • w) = r • toSh n M W w :=
  (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (pre n M)).app
    (op W)).hom.map_smul r _

noncomputable abbrev res (M : X.Modules) {W' W : X.Opens} (h : W' ≤ W) (s : Γ(M, W)) : Γ(M, W') :=
  M.presheaf.map (homOfLE h).op s

lemma res_res (M : X.Modules) {W₁ W₂ W₃ : X.Opens} (h₂₁ : W₂ ≤ W₁) (h₃₂ : W₃ ≤ W₂)
    (s : Γ(M, W₁)) : res M h₃₂ (res M h₂₁ s) = res M (h₃₂.trans h₂₁) s := by
  change (M.presheaf.map (homOfLE h₂₁).op ≫ M.presheaf.map (homOfLE h₃₂).op) s = _
  rw [← Functor.map_comp]
  rfl

lemma res_smul (M : X.Modules) {W' W : X.Opens} (h : W' ≤ W) (r : Γ(X, W)) (s : Γ(M, W)) :
    res M h (r • s) = X.presheaf.map (homOfLE h).op r • res M h s :=
  Modules.map_smul M (homOfLE h) r s

noncomputable abbrev preMap (M : X.Modules) {W W' : X.Opens} (j : W' ⟶ W)
    (w : ⋀[Γ(X, W)]^n Γ(M, W)) : ⋀[Γ(X, W')]^n Γ(M, W') :=
  show ⋀[Γ(X, W')]^n Γ(M, W') from (pre n M).map j.op (show (pre n M).obj (op W) from w)

lemma preMap_ιMulti (M : X.Modules) {W W' : X.Opens} (j : W' ⟶ W) (m : Fin n → Γ(M, W)) :
    preMap n M j (exteriorPower.ιMulti _ n m) =
      exteriorPower.ιMulti _ n (fun k => (M.presheaf.map j.op : Γ(M, W) ⟶ _) (m k)) :=
  PresheafOfModules.exteriorPower_map_ιMulti n M.val j.op m

lemma preMap_smul (M : X.Modules) {W W' : X.Opens} (j : W' ⟶ W)
    (r : Γ(X, W)) (w : ⋀[Γ(X, W)]^n Γ(M, W)) :
    preMap n M j (r • w) = X.presheaf.map j.op r • preMap n M j w :=
  (pre n M).map_smul j.op r (show (pre n M).obj (op W) from w)

lemma preMap_zero (M : X.Modules) {W W' : X.Opens} (j : W' ⟶ W) :
    preMap n M j (0 : ⋀[Γ(X, W)]^n Γ(M, W)) = 0 :=
  map_zero ((pre n M).map j.op).hom

lemma res_toSh (M : X.Modules) {W' W : X.Opens} (h : W' ≤ W) (w : ⋀[Γ(X, W)]^n Γ(M, W)) :
    res (det n M) h (toSh n M W w) = toSh n M W' (preMap n M (homOfLE h) w) := by
  have hnat := (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    (pre n M))).naturality (homOfLE h).op
  have hx := congrArg (fun φ => φ.hom (show (pre n M).obj (op W) from w)) hnat
  exact hx.symm

lemma toSh_locally_injective (M : X.Modules) {W : X.Opens} (w w' : ⋀[Γ(X, W)]^n Γ(M, W))
    (h : toSh n M W w = toSh n M W w') (x : X) (hx : x ∈ W) :
    ∃ (V : X.Opens) (i : V ≤ W), x ∈ V ∧ preMap n M (homOfLE i) w = preMap n M (homOfLE i) w' := by
  have hli : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (pre n M).presheaf) := inferInstance
  have hmem := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X)
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (pre n M).presheaf) (X := op W)
    (show (pre n M).presheaf.obj (op W) from w) (show (pre n M).presheaf.obj (op W) from w') h
  obtain ⟨V, f, hf, hxV⟩ := hmem x hx
  refine ⟨V, f.le, hxV, ?_⟩
  rw [show homOfLE f.le = f from Subsingleton.elim _ _]
  exact hf

lemma toSh_locally_surjective (M : X.Modules) {W : X.Opens} (c : Γ(det n M, W)) (x : X) (hx : x ∈
  W) :
    ∃ (V : X.Opens) (i : V ≤ W), x ∈ V ∧ ∃ w : ⋀[Γ(X, V)]^n Γ(M, V), toSh n M V w = res (det n M)
      i c := by
  have hls : TopCat.Presheaf.IsLocallySurjective
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (pre n M).presheaf) :=
    (inferInstance : CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (pre n M).presheaf))
  obtain ⟨V, i, ⟨w, hw⟩, hxV⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).mp hls W c x hx
  exact ⟨V, i, hxV, show ⋀[Γ(X, V)]^n Γ(M, V) from w, hw⟩

section Wedge

variable {n} {M : X.Modules} {U : X.Opens} (e : Fin n → Γ(M, U))

noncomputable abbrev eRes {W : X.Opens} (hW : W ≤ U) : Fin n → Γ(M, W) := fun i => res M hW (e i)

noncomputable def wedge {W : X.Opens} (hW : W ≤ U) : Γ(det n M, W) :=
  toSh n M W (exteriorPower.ιMulti _ n (eRes e hW))

lemma res_toSh_ιMulti {W : X.Opens} (hW : W ≤ U) :
    res (det n M) hW (toSh n M U (exteriorPower.ιMulti _ n e)) = wedge e hW := by
  rw [wedge, res_toSh, preMap_ιMulti]

lemma res_wedge {W W' : X.Opens} (hW : W ≤ U) (h : W' ≤ W) :
    res (det n M) h (wedge e hW) = wedge e (h.trans hW) := by
  rw [wedge, wedge, res_toSh, preMap_ιMulti]
  congr 2
  funext i
  exact res_res M hW h (e i)

variable (he : ∀ (W : X.Opens) (hW : W ≤ U), ∃ b : Module.Basis (Fin n) Γ(X, W) Γ(M, W),
  ∀ i, b i = M.presheaf.map (homOfLE hW).op (e i))

include he in
lemma exists_basis_eq {W : X.Opens} (hW : W ≤ U) :
    ∃ b : Module.Basis (Fin n) Γ(X, W) Γ(M, W), (b : Fin n → Γ(M, W)) = eRes e hW := by
  obtain ⟨b, hb⟩ := he W hW
  exact ⟨b, funext hb⟩

include he in
lemma smul_wedge_injective {W : X.Opens} (hW : W ≤ U) :
    Function.Injective fun g : Γ(X, W) => g • wedge e hW := by
  intro g g' hgg'
  rw [← sub_eq_zero]
  have h0 : (g - g') • wedge e hW = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr hgg'
  have h1 : toSh n M W ((g - g') • exteriorPower.ιMulti _ n (eRes e hW)) = toSh n M W 0 := by
    rw [toSh_smul, toSh_zero]; exact h0
  have key : ∀ x ∈ W, ∃ (V : X.Opens) (i : V ≤ W), x ∈ V ∧ X.presheaf.map (homOfLE i).op (g - g')
    = 0 := by
    intro x hx
    obtain ⟨V, i, hxV, hV⟩ := toSh_locally_injective n M _ _ h1 x hx
    refine ⟨V, i, hxV, ?_⟩
    rw [preMap_zero, preMap_smul, preMap_ιMulti] at hV
    obtain ⟨b, hb⟩ := exists_basis_eq e he (i.trans hW)
    have hfam : (fun k => (M.presheaf.map (homOfLE i).op : Γ(M, W) ⟶ _) (eRes e hW k)) = (b : Fin
      n → Γ(M, V)) := by
      rw [hb]; funext k; exact res_res M hW i (e k)
    rw [hfam] at hV
    exact smul_ιMulti_injective b (hV.trans (zero_smul _ _).symm)
  choose V hV using key
  refine X.sheaf.eq_of_locally_eq' (fun p : {x // x ∈ W} => V p.1 p.2) W
    (fun p => homOfLE (hV p.1 p.2).1) (fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, (hV x hx).2.1⟩) (g
      - g') 0
    (fun p => ?_)
  rw [map_zero]
  exact (hV p.1 p.2).2.2

include he in
lemma smul_wedge_surjective {W : X.Opens} (hW : W ≤ U) :
    Function.Surjective fun g : Γ(X, W) => g • wedge e hW := by
  intro c
  have key : ∀ x ∈ W, ∃ (V : X.Opens) (i : V ≤ W), x ∈ V ∧ ∃ r : Γ(X, V),
      res (det n M) i c = r • wedge e (i.trans hW) := by
    intro x hx
    obtain ⟨V, i, hxV, w, hw⟩ := toSh_locally_surjective n M c x hx
    obtain ⟨b, hb⟩ := exists_basis_eq e he (i.trans hW)
    obtain ⟨r, hr⟩ := exists_eq_smul_ιMulti b w
    refine ⟨V, i, hxV, r, ?_⟩
    rw [← hw, hr, toSh_smul, hb]
    rfl
  choose V i hxV r hr using key
  let ι := {x // x ∈ W}
  let Vf : ι → X.Opens := fun p => V p.1 p.2
  have hcover : W ≤ iSup Vf := fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV x hx⟩
  have hcompat : TopCat.Presheaf.IsCompatible X.sheaf.1 Vf (fun p => r p.1 p.2) := by
    intro p q
    rw [Subsingleton.elim (Opens.infLELeft (Vf p) (Vf q)) (homOfLE inf_le_left),
      Subsingleton.elim (Opens.infLERight (Vf p) (Vf q)) (homOfLE inf_le_right)]
    have hpq_p : Vf p ⊓ Vf q ≤ Vf p := inf_le_left
    have hpq_q : Vf p ⊓ Vf q ≤ Vf q := inf_le_right
    have hp : (X.presheaf.map (homOfLE hpq_p).op (r p.1 p.2) : Γ(X, Vf p ⊓ Vf q)) •
        wedge e (hpq_p.trans ((i p.1 p.2).trans hW)) = res (det n M) (hpq_p.trans (i p.1 p.2)) c
          := by
      rw [← res_wedge e ((i p.1 p.2).trans hW) hpq_p, ← res_smul, ← hr p.1 p.2, res_res]
    have hq : (X.presheaf.map (homOfLE hpq_q).op (r q.1 q.2) : Γ(X, Vf p ⊓ Vf q)) •
        wedge e (hpq_q.trans ((i q.1 q.2).trans hW)) = res (det n M) (hpq_q.trans (i q.1 q.2)) c
          := by
      rw [← res_wedge e ((i q.1 q.2).trans hW) hpq_q, ← res_smul, ← hr q.1 q.2, res_res]
    apply smul_wedge_injective e he (hpq_p.trans ((i p.1 p.2).trans hW))
    exact hp.trans hq.symm
  obtain ⟨g, hg, -⟩ := X.sheaf.existsUnique_gluing' Vf W (fun p => homOfLE (i p.1 p.2)) hcover
    (fun p => r p.1 p.2) hcompat
  refine ⟨show Γ(X, W) from g, ?_⟩
  let D : TopCat.Sheaf Ab X.toTopCat := ⟨(det n M).presheaf, (det n M).isSheaf⟩
  refine D.eq_of_locally_eq' Vf W (fun p => homOfLE (i p.1 p.2)) hcover _ c (fun p => ?_)
  change res (det n M) (i p.1 p.2) ((show Γ(X, W) from g) • wedge e hW) = res (det n M) (i p.1
    p.2) c
  rw [res_smul, res_wedge, hr p.1 p.2]
  congr 1
  exact hg p

include he in
theorem isFrameOn_toSh_ιMulti :
    IsFrameOn (M := det n M) (toSh n M U (exteriorPower.ιMulti _ n e)) U := by
  intro W hWU _
  have hres : (det n M).presheaf.map (homOfLE hWU).op (toSh n M U (exteriorPower.ιMulti _ n e)) =
      wedge e hWU := res_toSh_ιMulti e hWU
  simp only [hres]
  exact ⟨smul_wedge_injective e he hWU, smul_wedge_surjective e he hWU⟩

end Wedge

end AlgebraicGeometry.Scheme.Modules.Ws31H1

end SheafifiedExteriorFrame
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end ProofImplementation

noncomputable section
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
namespace AlgebraicCurves.Geometry.Sheaves.Proofs.SheafifiedExteriorFrame
universe u
open CategoryTheory
open Opposite
theorem s4root_AlgebraicGeometry_Scheme_Modules_isFrameOn_sheafificationAdjunction_unit_iotaMulti
    {X : Scheme.{u}} {n : ℕ} {M : X.Modules} {U : X.Opens} (e : Fin n → Γ(M, U))
    (he : ∀ (W : X.Opens) (hW : W ≤ U), ∃ b : Module.Basis (Fin n) Γ(X, W) Γ(M, W),
      ∀ i, b i = M.presheaf.map (homOfLE hW).op (e i)) :
    Scheme.Modules.IsFrameOn (M := Scheme.Modules.det n M)
      (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
          ((Scheme.Modules.presheafExteriorPower X n).obj M.val)).app (op U)
        (show ((Scheme.Modules.presheafExteriorPower X n).obj M.val).obj (op U) from
          exteriorPower.ιMulti (M := Γ(M, U)) Γ(X, U) n e))
      U :=
  AlgebraicGeometry.Scheme.Modules.Ws31H1.isFrameOn_toSh_ιMulti e he

end AlgebraicCurves.Geometry.Sheaves.Proofs.SheafifiedExteriorFrame

alias AlgebraicGeometry.Scheme.Modules.isFrameOn_sheafificationAdjunction_unit_iotaMulti := AlgebraicCurves.Geometry.Sheaves.Proofs.SheafifiedExteriorFrame.s4root_AlgebraicGeometry_Scheme_Modules_isFrameOn_sheafificationAdjunction_unit_iotaMulti

end

end Src_DotTwoNeronPort166

section Src_DotTwoNeronPort213

noncomputable section

universe u

namespace AlgebraicGeometry.OModulePresheaf

open CategoryTheory Opposite TopologicalSpace

section IdealSmulInfra

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))

def IdealAnnihilates (I : V.IdealSheafData) (F : OModulePresheaf π) : Prop :=
  ∀ U : V.affineOpens, ∀ a ∈ I.ideal U, ∀ x : F.obj U.1, a • x = 0

def idealSections (I : V.IdealSheafData) (U : V.Opens) : Ideal Γ(V, U) :=
  RingHom.ker (I.subschemeι.app U).hom

theorem idealSections_eq_ideal (I : V.IdealSheafData) (U : V.affineOpens) :
    idealSections I U.1 = I.ideal U :=
  I.ker_subschemeι_app U

theorem idealSections_res (I : V.IdealSheafData) {U U' : V.Opens} (h : U ≤ U')
    (a : Γ(V, U')) (ha : a ∈ idealSections I U') :
    (V.presheaf.map (homOfLE h).op).hom a ∈ idealSections I U := by
  change (I.subschemeι.app U).hom ((V.presheaf.map (homOfLE h).op).hom a) = 0
  rw [← CommRingCat.comp_apply, I.subschemeι.naturality, CommRingCat.comp_apply,
    show (I.subschemeι.app U').hom a = 0 from ha, map_zero]

theorem idealSections_pow_res (I : V.IdealSheafData) (k : ℕ)
    {U U' : V.Opens} (h : U ≤ U') (a : Γ(V, U'))
    (ha : a ∈ idealSections I U' ^ k) :
    (V.presheaf.map (homOfLE h).op).hom a ∈ idealSections I U ^ k := by
  have hle : (idealSections I U').map (V.presheaf.map (homOfLE h).op).hom
      ≤ idealSections I U :=
    Ideal.map_le_iff_le_comap.mpr fun b hb => idealSections_res I h b hb
  have hmap : ∀ m, (idealSections I U' ^ m).map (V.presheaf.map (homOfLE h).op).hom
      ≤ idealSections I U ^ m := by
    intro m
    rw [Ideal.map_pow]
    induction m with
    | zero => simp only [pow_zero, le_refl]
    | succ m ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hle
  exact hmap k (Ideal.mem_map_of_mem _ ha)

def idealPowSub (I : V.IdealSheafData) (F : OModulePresheaf π) (k : ℕ)
    (U : V.Opens) : Submodule R (F.obj U) :=
  letI := (Scheme.TwoAffineOpenCover.algebraOfHom π U).toModule; haveI := F.isScalarTower U
  (idealSections I U ^ k • (⊤ : Submodule Γ(V, U) (F.obj U))).restrictScalars R

theorem idealPowSub_res (I : V.IdealSheafData) (F : OModulePresheaf π) (k : ℕ)
    {U U' : V.Opens} (h : U ≤ U') (x : F.obj U')
    (hx : x ∈ idealPowSub π I F k U') :
    F.res h x ∈ idealPowSub π I F k U := by
  let := (Scheme.TwoAffineOpenCover.algebraOfHom π U').toModule; have := F.isScalarTower U'
  let := (Scheme.TwoAffineOpenCover.algebraOfHom π U).toModule; have := F.isScalarTower U
  rw [idealPowSub, Submodule.restrictScalars_mem] at hx ⊢
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha y _
    rw [F.res_smul h a y]
    exact Submodule.smul_mem_smul (idealSections_pow_res I k h a ha) trivial
  · intro y z hy hz; rw [map_add]; exact add_mem hy hz

def idealPow (I : V.IdealSheafData) (F : OModulePresheaf π) (k : ℕ) :
    OModulePresheaf π where
  obj U := idealPowSub π I F k U
  addCommGroup U := inferInstance
  module U := inferInstance
  moduleSections U :=
    letI := (Scheme.TwoAffineOpenCover.algebraOfHom π U).toModule; haveI := F.isScalarTower U
    inferInstanceAs (Module Γ(V, U)
      ((idealSections I U ^ k • (⊤ : Submodule _ _)).restrictScalars R))
  isScalarTower U := by
    let := (Scheme.TwoAffineOpenCover.algebraOfHom π U).toModule; have := F.isScalarTower U
    exact inferInstanceAs (IsScalarTower R Γ(V, U)
      ((idealSections I U ^ k • (⊤ : Submodule _ _)).restrictScalars R))
  res {U U'} h := LinearMap.codRestrict (idealPowSub π I F k U)
    ((F.res h).comp (idealPowSub π I F k U').subtype)
    (fun x => idealPowSub_res π I F k h x.1 x.2)
  res_smul {U U'} h a x := by
    let := (Scheme.TwoAffineOpenCover.algebraOfHom π U').toModule; have := F.isScalarTower U'
    let := (Scheme.TwoAffineOpenCover.algebraOfHom π U).toModule; have := F.isScalarTower U
    exact Subtype.ext (F.res_smul h a x.1)
  res_refl U := LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun (F.res_refl U) x.1)
  res_comp {U U' U''} h h' := LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun (F.res_comp h h') x.1)

theorem mem_idealPowSub_iff_of_affine (I : V.IdealSheafData) (F : OModulePresheaf π)
    (k : ℕ) (U : V.affineOpens) (x : F.obj U.1) :
    (⟨x, Submodule.mem_top⟩ : (⊤ : Submodule R (F.obj U.1))).1 ∈
        idealPowSub π I F k U.1
      ↔ x ∈ (I.ideal U ^ k • (⊤ : Submodule Γ(V, U.1) (F.obj U.1))) := by
  let := (Scheme.TwoAffineOpenCover.algebraOfHom π U.1).toModule; have := F.isScalarTower U.1
  rw [idealPowSub, Submodule.restrictScalars_mem,
    idealSections_eq_ideal]

end IdealSmulInfra

section QuotPMod

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))

theorem idealPowSub_antitone (I : V.IdealSheafData) (F : OModulePresheaf π)
    {k k' : ℕ} (h : k ≤ k') (U : V.Opens) :
    idealPowSub π I F k' U ≤ idealPowSub π I F k U := by
  let := (Scheme.TwoAffineOpenCover.algebraOfHom π U).toModule; have := F.isScalarTower U
  exact fun x hx => Submodule.smul_mono (Ideal.pow_le_pow_right h) le_rfl hx

def idealPowSuccSub (I : V.IdealSheafData) (F : OModulePresheaf π) (k : ℕ) (U : V.Opens) :
    Submodule R ((idealPow π I F k).obj U) :=
  (idealPowSub π I F (k + 1) U).comap
    (idealPowSub π I F k U).subtype

theorem idealPowSub_smul_mem (I : V.IdealSheafData) (F : OModulePresheaf π) (k : ℕ)
    (U : V.Opens) (a : Γ(V, U)) (x : F.obj U)
    (hx : x ∈ idealPowSub π I F k U) :
    a • x ∈ idealPowSub π I F k U := by
  let := (Scheme.TwoAffineOpenCover.algebraOfHom π U).toModule; have := F.isScalarTower U
  rw [idealPowSub, Submodule.restrictScalars_mem] at hx ⊢
  exact Submodule.smul_mem _ a hx

theorem idealPowSuccSub_smul_mem (I : V.IdealSheafData) (F : OModulePresheaf π) (k : ℕ)
    (U : V.Opens) (a : Γ(V, U)) (x : (idealPow π I F k).obj U)
    (hx : x ∈ idealPowSuccSub π I F k U) :
    a • x ∈ idealPowSuccSub π I F k U := by
  let := (Scheme.TwoAffineOpenCover.algebraOfHom π U).toModule; have := F.isScalarTower U
  erw [idealPowSuccSub, Submodule.mem_comap, idealPowSub,
    Submodule.restrictScalars_mem] at hx ⊢
  exact Submodule.smul_mem _ a hx

abbrev idealPowQuotModuleSections (I : V.IdealSheafData) (F : OModulePresheaf π) (k : ℕ) (U :
    V.Opens) :
    Module Γ(V, U) ((idealPow π I F k).obj U
      ⧸ idealPowSuccSub π I F k U) := by
  set p := idealPowSuccSub π I F k U
  letI : SMul Γ(V, U) (_ ⧸ p) :=
    { smul := fun a => Quotient.map' (a • ·) fun x y h => by
        rw [Submodule.quotientRel_def] at h ⊢
        rw [← smul_sub]; exact idealPowSuccSub_smul_mem π I F k U a (x - y) h }
  have key : ∀ (a : Γ(V, U)) (y : (idealPow π I F k).obj U),
      a • p.mkQ y = p.mkQ (a • y) := fun _ _ => rfl
  exact
  { smul := (· • ·), add_smul := fun a b x => by
      obtain ⟨y, rfl⟩ := p.mkQ_surjective x; rw [key, key, key, ← map_add, add_smul]
    one_smul := fun x => by
      obtain ⟨y, rfl⟩ := p.mkQ_surjective x; rw [key, one_smul]
    mul_smul := fun a b x => by
      obtain ⟨y, rfl⟩ := p.mkQ_surjective x; rw [key, key, key, mul_smul]
    smul_zero := fun a => by rw [← map_zero p.mkQ, key, smul_zero]
    smul_add := fun a x₁ x₂ => by
      obtain ⟨y₁, rfl⟩ := p.mkQ_surjective x₁; obtain ⟨y₂, rfl⟩ := p.mkQ_surjective x₂
      rw [← map_add, key, smul_add, map_add, key, key]
    zero_smul := fun x => by
      obtain ⟨y, rfl⟩ := p.mkQ_surjective x; rw [key, zero_smul, map_zero] }

theorem idealPowQuot_smul_mk (I : V.IdealSheafData) (F : OModulePresheaf π) (k : ℕ)
    (U : V.Opens) (a : Γ(V, U)) (y : (idealPow π I F k).obj U) :
    letI := idealPowQuotModuleSections π I F k U
    a • (idealPowSuccSub π I F k U).mkQ y
      = (idealPowSuccSub π I F k U).mkQ (a • y) :=
  rfl

def idealPowQuot (I : V.IdealSheafData) (F : OModulePresheaf π) (k : ℕ) :
    OModulePresheaf π where
  obj U := (idealPow π I F k).obj U ⧸ idealPowSuccSub π I F k U
  addCommGroup U := inferInstance
  module U := inferInstance
  moduleSections U := idealPowQuotModuleSections π I F k U
  isScalarTower U := by
    let := (Scheme.TwoAffineOpenCover.algebraOfHom π U).toModule; let :=
      idealPowQuotModuleSections π I F k U
    refine ⟨fun r a x => ?_⟩
    obtain ⟨y, rfl⟩ := (idealPowSuccSub π I F k U).mkQ_surjective x
    rw [idealPowQuot_smul_mk, idealPowQuot_smul_mk, ← map_smul]
    exact congrArg _
      ((idealPow π I F k).isScalarTower U |>.smul_assoc r a y)
  res {U U'} h := Submodule.mapQ _ _ ((idealPow π I F k).res h)
    (fun x hx => idealPowSub_res π I F (k + 1) h _ hx)
  res_smul {U U'} h a x := by
    let := idealPowQuotModuleSections π I F k U'
    let := idealPowQuotModuleSections π I F k U
    obtain ⟨y, rfl⟩ := (idealPowSuccSub π I F k U').mkQ_surjective x
    rw [idealPowQuot_smul_mk]
    change (idealPowSuccSub π I F k U).mkQ
        ((idealPow π I F k).res h (a • y)) = _
    rw [(idealPow π I F k).res_smul h a y, ← idealPowQuot_smul_mk]
    rfl
  res_refl U := LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := (idealPowSuccSub π I F k U).mkQ_surjective x
    exact congrArg ((idealPowSuccSub π I F k U).mkQ)
      (LinearMap.congr_fun ((idealPow π I F k).res_refl U) y)
  res_comp {U U' U''} h h' := LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := (idealPowSuccSub π I F k U'').mkQ_surjective x
    exact congrArg ((idealPowSuccSub π I F k U).mkQ)
      (LinearMap.congr_fun ((idealPow π I F k).res_comp h h') y)

def idealPowSuccInc (I : V.IdealSheafData) (F : OModulePresheaf π) (k : ℕ) :
    OModulePresheaf.AffHom (idealPow π I F (k + 1))
      (idealPow π I F k) where
  app U := Submodule.inclusion
    (idealPowSub_antitone π I F k.le_succ U.1)
  app_smul _U _a _x := rfl
  naturality {_U _U'} _h := LinearMap.ext fun _x => Subtype.ext rfl

def idealPowSES (I : V.IdealSheafData) (F : OModulePresheaf π) (k : ℕ) :
    OModulePresheaf.AffSES (idealPow π I F (k + 1))
      (idealPow π I F k) (idealPowQuot π I F k) where
  inc := idealPowSuccInc π I F k
  proj :=
    { app := fun U => (idealPowSuccSub π I F k U.1).mkQ
      app_smul := fun U a y => (idealPowQuot_smul_mk π I F k U.1 a y).symm
      naturality := fun {U U'} h => LinearMap.ext fun _ => rfl }
  injective U := Submodule.inclusion_injective
    (idealPowSub_antitone π I F k.le_succ U.1)
  surjective U := (idealPowSuccSub π I F k U.1).mkQ_surjective
  exact U := by
    refine le_antisymm (LinearMap.range_le_ker_iff.mpr (LinearMap.ext fun y => ?_)) fun x hx => ?_
    · change (idealPowSuccSub π I F k U.1).mkQ (Submodule.inclusion
        (idealPowSub_antitone π I F k.le_succ U.1) y) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr y.2
    · have hx' : x ∈ idealPowSuccSub π I F k U.1 :=
        (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hx :
          (idealPowSuccSub π I F k U.1).mkQ x = 0)
      refine ⟨⟨(idealPowSub π I F k U.1).subtype x, hx'⟩, ?_⟩
      change Submodule.inclusion (idealPowSub_antitone π I F k.le_succ U.1) _ = x
      apply Subtype.ext
      change (idealPowSub π I F k U.1).subtype x
        = (idealPowSub π I F k U.1).subtype x
      rfl

theorem idealAnnihilates_idealPowQuot (I : V.IdealSheafData) (F : OModulePresheaf π) (k : ℕ) :
    IdealAnnihilates π I (idealPowQuot π I F k) := by
  intro U a ha x
  let := (Scheme.TwoAffineOpenCover.algebraOfHom π U.1).toModule; have := F.isScalarTower U.1
  obtain ⟨y, rfl⟩ := (idealPowSES π I F k).surjective U x
  rw [← (idealPowSES π I F k).proj.app_smul U a y]
  change (idealPowSuccSub π I F k U.1).mkQ (a • y) = 0
  refine (Submodule.Quotient.mk_eq_zero _).mpr
    (show a • y ∈ idealPowSuccSub π I F k U.1 from ?_)
  change a • (idealPowSub π I F k U.1).subtype y
    ∈ idealPowSub π I F (k + 1) U.1
  rw [idealPowSub, Submodule.restrictScalars_mem, pow_succ',
    Submodule.mul_smul]
  exact Submodule.smul_mem_smul ((idealSections_eq_ideal I U).symm ▸ ha) y.2

end QuotPMod

section ZeroSES

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))

theorem idealPowSub_zero (I : V.IdealSheafData) (F : OModulePresheaf π)
    (U : V.Opens) : idealPowSub π I F 0 U = ⊤ := by
  let := (Scheme.TwoAffineOpenCover.algebraOfHom π U).toModule; have := F.isScalarTower U
  simp [idealPowSub, pow_zero, Submodule.top_smul]

def idealPowZeroSES (I : V.IdealSheafData) (F : OModulePresheaf π) :
    OModulePresheaf.AffSES (OModulePresheaf.zero π) (idealPow π I F 0) F where
  inc := OModulePresheaf.AffHom.zeroFrom _
  proj :=
    { app := fun U => (idealPowSub π I F 0 U.1).subtype
      app_smul := fun _ _ _ => rfl
      naturality := fun {_U _U'} _h => LinearMap.ext fun _x => rfl }
  injective _ _ _ _ := Subsingleton.elim _ _
  surjective U x := ⟨⟨x, idealPowSub_zero π I F U.1 ▸ Submodule.mem_top⟩, rfl⟩
  exact _U := le_antisymm (fun _ ⟨_, hz⟩ => hz ▸ LinearMap.mem_ker.mpr rfl)
    (fun _x hx => ⟨0, Subtype.ext (LinearMap.mem_ker.mp hx).symm⟩)

end ZeroSES

end AlgebraicGeometry.OModulePresheaf

end

end Src_DotTwoNeronPort213

section Src_DotTwoNeronPort216

public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.OModulePresheaf

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

section KerImCoker

variable {F G : OModulePresheaf π} (φ : Hom F G)

theorem isCoherent_ker [IsLocallyNoetherian V] (hF : F.IsCoherent) : (ker φ).IsCoherent := fun U =>
  by
  have := hF U
  have : IsNoetherianRing Γ(V, U.1) := IsLocallyNoetherian.component_noetherian U
  have := isNoetherian_of_isNoetherianRing_of_finite Γ(V, U.1) (F.obj U.1)
  exact Module.Finite.of_injective ((kerImSES φ).inc.appSections U.1) ((kerImSES φ).injective U.1)

theorem isCoherent_im (hF : F.IsCoherent) : (im φ).IsCoherent := fun U => by
  have := hF U
  exact Module.Finite.of_surjective ((kerImSES φ).proj.appSections U.1) ((kerImSES φ).surjective
    U.1)

theorem isCoherent_coker (hG : G.IsCoherent) : (coker φ).IsCoherent := fun U => by
  have := hG U
  exact Module.Finite.of_surjective ((imCokerSES φ).proj.appSections U.1) ((imCokerSES
    φ).surjective U.1)

theorem isQuasicoherent_coker (hG : G.IsQuasicoherent) (hF : F.IsQuasicoherent) :
    (coker φ).IsQuasicoherent := fun U f => by
  refine ⟨fun x => x.inductionOn' fun x₀ => ?_, fun y => y.inductionOn' fun y₀ hy => ?_⟩
  · obtain ⟨n, y, hy⟩ := (hG U f).1 x₀
    exact ⟨n, Submodule.Quotient.mk y, congrArg Submodule.Quotient.mk hy⟩
  · obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp hy
    obtain ⟨n, w, hw⟩ := (hF U f).1 z
    have h1 : G.res (V.basicOpen_le f) ((f ^ n : Γ(V, U.1)) • y₀ - φ.app U.1 w) = 0 := by
      rw [map_sub, G.res_smul, ← hz, ← φ.app_smul, ← hw]
      exact sub_eq_zero.mpr (φ.naturality_apply (V.basicOpen_le f) w)
    obtain ⟨m, hm⟩ := (hG U f).2 _ h1
    rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add] at hm
    exact ⟨m + n, (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨(f ^ m : Γ(V, U.1)) • w, (φ.app_smul U.1 _ _).trans hm.symm⟩⟩

theorem isQuasicoherent_ker (hF : F.IsQuasicoherent) (hG : G.IsQuasicoherent) :
    (ker φ).IsQuasicoherent := fun U f => by
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨n, y', hy'⟩ := (hF U f).1 x.1
    have h1 : G.res (V.basicOpen_le f) (φ.app U.1 y') = 0 := by
      have hnat := φ.naturality_apply (V.basicOpen_le f) y'
      rw [hy', φ.app_smul, LinearMap.mem_ker.mp x.2, smul_zero] at hnat
      exact hnat.symm
    obtain ⟨m, hm⟩ := (hG U f).2 _ h1
    refine ⟨m + n, ⟨(f ^ m : Γ(V, U.1)) • y',
      LinearMap.mem_ker.mpr ((φ.app_smul U.1 _ _).trans hm)⟩, Subtype.ext ?_⟩
    change F.res (V.basicOpen_le f) ((f ^ m : Γ(V, U.1)) • y')
      = (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom (f ^ (m + n)) • x.1
    rw [F.res_smul, hy', smul_smul, ← map_mul, ← pow_add]
  · exact ((hF U f).2 y.1 (congrArg Subtype.val hy)).imp fun n hn => Subtype.ext hn

theorem isQuasicoherent_im (hF : F.IsQuasicoherent) (hG : G.IsQuasicoherent) :
    (im φ).IsQuasicoherent := fun U f => by
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨s, hs⟩ := x.2
    obtain ⟨n, y', hy'⟩ := (hF U f).1 s
    refine ⟨n, ⟨φ.app U.1 y', y', rfl⟩, Subtype.ext ?_⟩
    change G.res (V.basicOpen_le f) (φ.app U.1 y')
      = (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom (f ^ n) • x.1
    rw [← φ.naturality_apply, hy', φ.app_smul, hs]
  · exact ((hG U f).2 y.1 (congrArg Subtype.val hy)).imp fun n hn => Subtype.ext hn

end KerImCoker

theorem isCoherent_prod {F G : OModulePresheaf π} (hF : F.IsCoherent) (hG : G.IsCoherent) :
    (F.prod G).IsCoherent :=
  fun U => by have := hF U; have := hG U; exact Module.Finite.prod

theorem isQuasicoherent_prod {F G : OModulePresheaf π} (hF : F.IsQuasicoherent) (hG :
  G.IsQuasicoherent) :
    (F.prod G).IsQuasicoherent := fun U f => by
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨n₁, y₁, hy₁⟩ := (hF U f).1 x.1; obtain ⟨n₂, y₂, hy₂⟩ := (hG U f).1 x.2
    exact ⟨n₁ + n₂, ((f ^ n₂ : Γ(V, U.1)) • y₁, (f ^ n₁ : Γ(V, U.1)) • y₂), Prod.ext
      (show F.res _ ((f ^ n₂ : Γ(V, U.1)) • y₁) = _ • x.1 by
        rw [F.res_smul, hy₁, smul_smul, ← map_mul, ← pow_add, Nat.add_comm])
      (show G.res _ ((f ^ n₁ : Γ(V, U.1)) • y₂) = _ • x.2 by
        rw [G.res_smul, hy₂, smul_smul, ← map_mul, ← pow_add])⟩
  · obtain ⟨n₁, hn₁⟩ := (hF U f).2 y.1 (congrArg Prod.fst hy)
    obtain ⟨n₂, hn₂⟩ := (hG U f).2 y.2 (congrArg Prod.snd hy)
    exact ⟨n₁ + n₂, Prod.ext
      (show (f ^ (n₁ + n₂) : Γ(V, U.1)) • y.1 = 0 by
        rw [Nat.add_comm, pow_add, mul_smul, hn₁, smul_zero])
      (show (f ^ (n₁ + n₂) : Γ(V, U.1)) • y.2 = 0 by
        rw [pow_add, mul_smul, hn₂, smul_zero])⟩

theorem isCoherent_pow {F : OModulePresheaf π} (n : ℕ) (hF : F.IsCoherent) : (F.pow n).IsCoherent :=
  fun U => by have := hF U; exact Module.Finite.pi

theorem isQuasicoherent_pow {F : OModulePresheaf π} (n : ℕ) (hF : F.IsQuasicoherent) :
    (F.pow n).IsQuasicoherent := fun U f => by
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · choose m y' hy' using fun i => (hF U f).1 (x i)
    refine ⟨∑ i, m i, fun i => (f ^ ((∑ j, m j) - m i) : Γ(V, U.1)) • y' i, funext fun i => ?_⟩
    change F.res _ ((f ^ ((∑ j, m j) - m i) : Γ(V, U.1)) • y' i)
      = (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom (f ^ ∑ j, m j) • x i
    rw [F.res_smul, hy' i, smul_smul, ← map_mul, ← pow_add,
      Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))]
  · choose m hm using fun i => (hF U f).2 (y i) (congrFun hy i)
    refine ⟨∑ i, m i, funext fun i => show (f ^ ∑ j, m j : Γ(V, U.1)) • y i = 0 from ?_⟩
    rw [show (∑ j, m j) = ((∑ j, m j) - m i) + m i from (Nat.sub_add_cancel
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))).symm,
      pow_add, mul_smul, hm i, smul_zero]

theorem isQuasicoherent_restrOpen {F : OModulePresheaf π} (W₀ : V.Opens)
    (haff : ∀ U : V.affineOpens, IsAffineOpen (U.1 ⊓ W₀)) (hF : F.IsQuasicoherent) :
    (F.restrOpen W₀).IsQuasicoherent := fun U f => by
  have hbo : V.basicOpen ((V.presheaf.map (homOfLE (inf_le_left : U.1 ⊓ W₀ ≤ U.1)).op).hom f)
      = V.basicOpen f ⊓ W₀ := by
    rw [Scheme.basicOpen_res, inf_right_comm, inf_eq_right.mpr (V.basicOpen_le f)]
  obtain ⟨hs, ha⟩ := hF ⟨U.1 ⊓ W₀, haff U⟩
    ((V.presheaf.map (homOfLE (inf_le_left : U.1 ⊓ W₀ ≤ U.1)).op).hom f)
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · let x₀ : F.obj (V.basicOpen f ⊓ W₀) := x
    obtain ⟨n, y, hy⟩ := hs (F.res hbo.le x₀)
    refine ⟨n, y, show F.res (inf_le_inf_right W₀ (V.basicOpen_le f)) y
      = (V.presheaf.map (homOfLE (inf_le_left : V.basicOpen f ⊓ W₀ ≤ V.basicOpen f)).op).hom
          ((V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom (f ^ n)) • x₀ from ?_⟩
    have key := congrArg (F.res hbo.ge) hy
    rw [F.res_res, F.res_smul, F.res_res, F.res_refl_apply] at key
    refine key.trans (congrArg (· • x₀) ?_)
    simp only [map_pow, ← CommRingCat.comp_apply, ← V.presheaf.map_comp, ← op_comp, homOfLE_comp]
  · let y₀ : F.obj (U.1 ⊓ W₀) := y
    refine (ha y₀ ?_).imp fun n hn => ?_
    · exact (F.res_res hbo.le (inf_le_inf_right W₀ (V.basicOpen_le f)) y₀).symm.trans
        ((congrArg (F.res hbo.le) (show F.res _ y = 0 from hy)).trans (map_zero _))
    · change (V.presheaf.map (homOfLE (inf_le_left : U.1 ⊓ W₀ ≤ U.1)).op).hom (f ^ n) • y₀ = 0
      rw [map_pow]; exact hn

theorem isCoherent_unit (π : V ⟶ Spec (.of R)) : (unit π).IsCoherent :=
  fun U => Module.Finite.self Γ(V, U.1)

theorem isQuasicoherent_unit (π : V ⟶ Spec (.of R)) : (unit π).IsQuasicoherent := by
  intro U f
  have := U.2.isLocalization_basicOpen f
  refine ⟨fun x₀ => ?_, fun y hy => ?_⟩
  · let x : Γ(V, V.basicOpen f) := x₀
    obtain ⟨⟨y, _, n, rfl⟩, hxy⟩ :=
      IsLocalization.surj (S := Γ(V, V.basicOpen f)) (.powers f) x
    exact ⟨n, y, hxy.symm.trans (mul_comm x _)⟩
  · obtain ⟨⟨_, n, rfl⟩, hc⟩ :=
      (IsLocalization.map_eq_zero_iff (S := Γ(V, V.basicOpen f)) (.powers f) y).mp hy
    exact ⟨n, hc⟩

section PushUnit

variable {Z : Scheme.{u}} (i : Z ⟶ V) [IsClosedImmersion i]

theorem isCoherent_pushforwardUnit : (pushforwardUnit π i).IsCoherent := fun U => by
  change @Module.Finite Γ(V, U.1) Γ(Z, i ⁻¹ᵁ U.1) _ _
    (Module.compHom _ (i.appLE U.1 (i ⁻¹ᵁ U.1) le_rfl).hom)
  let : Algebra Γ(V, U.1) Γ(Z, i ⁻¹ᵁ U.1) := (i.appLE U.1 (i ⁻¹ᵁ U.1) le_rfl).hom.toAlgebra
  exact Module.Finite.of_surjective (Algebra.linearMap _ _) fun x =>
    (i.app_surjective U.1 U.2 x).imp fun a ha =>
      show (i.appLE U.1 _ le_rfl).hom a = x by rw [Scheme.Hom.appLE_eq_app]; exact ha

theorem isQuasicoherent_pushforwardUnit : (pushforwardUnit π i).IsQuasicoherent := fun U f => by
  let S := unit (i ≫ π)
  set g : Γ(Z, i ⁻¹ᵁ U.1) := (i.app U.1).hom f with hg_def
  have hbo : i ⁻¹ᵁ V.basicOpen f = Z.basicOpen g := Scheme.preimage_basicOpen i f
  obtain ⟨hs, ha⟩ := isQuasicoherent_unit (i ≫ π) ⟨i ⁻¹ᵁ U.1, U.2.preimage i⟩ g
  have hpow : ∀ n (y : Γ(Z, i ⁻¹ᵁ U.1)),
      (f ^ n : Γ(V, U.1)) • (show (pushforwardUnit π i).obj U.1 from y) = g ^ n * y := fun n y => by
    change (i.appLE U.1 (i ⁻¹ᵁ U.1) le_rfl).hom (f ^ n) * y = _
    rw [map_pow, Scheme.Hom.appLE_eq_app]
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · let x₀ : Γ(Z, i ⁻¹ᵁ V.basicOpen f) := x
    obtain ⟨n, y, hny⟩ := hs (S.res hbo.ge x₀)
    refine ⟨n, y, ?_⟩
    have key := congrArg (S.res hbo.le) hny
    have hback : S.res hbo.le (S.res hbo.ge x₀) = x₀ :=
      (S.res_res hbo.le hbo.ge x₀).trans (S.res_refl_apply _ x₀)
    erw [S.res_res, S.res_smul] at key
    erw [hback] at key
    change S.res ((Opens.map i.base).monotone (V.basicOpen_le f)) y
      = (i.appLE (V.basicOpen f) (i ⁻¹ᵁ V.basicOpen f) le_rfl).hom
          ((V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom (f ^ n)) * x₀
    refine key.trans ?_
    congr 1
    rw [← CommRingCat.comp_apply (f := V.presheaf.map _), Scheme.Hom.map_appLE,
      ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp, map_pow,
      map_pow]
    congr 1
  · refine (ha y ?_).imp fun n hn => (hpow n y).trans hn
    refine (S.res_res hbo.ge ((Opens.map i.base).monotone (V.basicOpen_le f)) y).symm.trans ?_
    exact (congrArg (S.res hbo.ge)
      (show S.res ((Opens.map i.base).monotone (V.basicOpen_le f)) y = 0 from hy)).trans
        (map_zero _)

end PushUnit

noncomputable def AffSES.powSucc (F : OModulePresheaf π) (m : ℕ) :
    AffSES (F.pow m) (F.pow (m + 1)) F := by
  let ιapp : ∀ U : V.affineOpens, (F.pow m).obj U.1 →ₗ[R] (F.pow (m + 1)).obj U.1 :=
    fun U => LinearMap.pi fun k =>
      Fin.lastCases (0 : (Fin m → F.obj U.1) →ₗ[R] F.obj U.1) (fun j => LinearMap.proj j) k
  have hlast : ∀ (U : V.affineOpens) (g : (F.pow m).obj U.1), ιapp U g (Fin.last m) = 0 := by
    intro U g
    change (Fin.lastCases (0 : (Fin m → F.obj U.1) →ₗ[R] F.obj U.1)
      (fun j => LinearMap.proj j) (Fin.last m) : _ →ₗ[R] _) g = 0
    rw [Fin.lastCases_last]; rfl
  have hcast : ∀ (U : V.affineOpens) (g : (F.pow m).obj U.1) (j : Fin m),
      ιapp U g j.castSucc = (g : Fin m → F.obj U.1) j := by
    intro U g j
    change (Fin.lastCases (0 : (Fin m → F.obj U.1) →ₗ[R] F.obj U.1)
      (fun j => LinearMap.proj j) j.castSucc : _ →ₗ[R] _) g = g j
    rw [Fin.lastCases_castSucc]; rfl
  exact
    { inc :=
        { app := ιapp
          app_smul := fun U a g => funext fun k => by
            refine Fin.lastCases ?_ (fun j => ?_) k
            · rw [show (a • ιapp U g) (Fin.last m) = a • ιapp U g (Fin.last m) from rfl,
                hlast U (a • g), hlast U g, smul_zero]
            · rw [show (a • ιapp U g) j.castSucc = a • ιapp U g j.castSucc from rfl,
                hcast U (a • g) j, hcast U g j]; rfl
          naturality := fun {U U'} h => LinearMap.ext fun g => funext fun k => by
            refine Fin.lastCases ?_ (fun j => ?_) k
            · rw [LinearMap.comp_apply, LinearMap.comp_apply,
                show (F.pow (m + 1)).res h (ιapp U' g) (Fin.last m)
                  = F.res h (ιapp U' g (Fin.last m)) from rfl,
                hlast U, hlast U', map_zero]
            · rw [LinearMap.comp_apply, LinearMap.comp_apply,
                show (F.pow (m + 1)).res h (ιapp U' g) j.castSucc
                  = F.res h (ιapp U' g j.castSucc) from rfl,
                hcast U, hcast U']; rfl }
      proj :=
        { app := fun U => LinearMap.proj (R := R) (φ := fun _ : Fin (m + 1) => F.obj U.1)
            (Fin.last m)
          app_smul := fun U a x => rfl
          naturality := fun {U U'} h => rfl }
      injective := fun U g g' hgg' => funext fun j =>
        (hcast U g j).symm.trans ((congrFun hgg' j.castSucc).trans (hcast U g' j))
      surjective := fun U x => ⟨fun _ => x, rfl⟩
      exact := fun U => le_antisymm
        (LinearMap.range_le_ker_iff.mpr (LinearMap.ext fun g => hlast U g))
        (fun g hg => ⟨fun j => g j.castSucc, funext fun k => Fin.lastCases
          ((hlast U _).trans (LinearMap.mem_ker.mp hg).symm)
          (fun j => hcast U _ j) k⟩) }

end AlgebraicGeometry.OModulePresheaf

end

end Src_DotTwoNeronPort216

section Src_DotTwoNeronPort256

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace Scheme_OrderedAffineCoverOf_ker_d_zero_eq_range_aug

open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open Opposite

noncomputable section

namespace AlgebraicGeometry
namespace Scheme
open Scheme
namespace OrderedAffineCoverOf
open OrderedAffineCoverOf
namespace Acyclic

universe u
section ResHelpers

variable {V : Scheme.{u}}

theorem res_refl {O : V.Opens} (h : O ≤ O) (x : Γ(V, O)) :
    (V.presheaf.map (homOfLE h).op).hom x = x := by
  have : (homOfLE h : O ⟶ O) = 𝟙 O := rfl
  rw [this, op_id, V.presheaf.map_id]; rfl

theorem res_res {O₁ O₂ O₃ : V.Opens} (h12 : O₁ ≤ O₂) (h23 : O₂ ≤ O₃)
    (x : Γ(V, O₃)) :
    (V.presheaf.map (homOfLE h12).op).hom ((V.presheaf.map (homOfLE h23).op).hom x)
      = (V.presheaf.map (homOfLE (h12.trans h23)).op).hom x := by
  rw [← CommRingCat.comp_apply, ← V.presheaf.map_comp]; rfl

theorem altC_at_eq {W : V.Opens} {K : Scheme.OrderedAffineCoverOf W}
    {n : ℕ} (z : K.cochain n) {σ τ : K.Idx n} (h : σ = τ)
    {O : V.Opens} (hσ : O ≤ K.inter σ) (hτ : O ≤ K.inter τ) :
    (V.presheaf.map (homOfLE hσ).op).hom (z σ)
      = (V.presheaf.map (homOfLE hτ).op).hom (z τ) := by
  subst h; rfl

end ResHelpers

section Idx0
variable {V : Scheme.{u}} {W : V.Opens} (K : Scheme.OrderedAffineCoverOf W) (i₀ : K.ι)

def idx0 : K.Idx 0 :=
  ⟨fun _ => i₀, fun a b h => absurd (Subsingleton.elim (α := Fin 1) a b) (ne_of_lt h)⟩
end Idx0

section Acyclic0

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
variable {W : V.Opens} (K : Scheme.OrderedAffineCoverOf W)
include π

theorem affine_acyclic₀ :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    LinearMap.ker (K.d π 0) = LinearMap.range (K.aug π) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections π
  refine le_antisymm (fun z hz => ?_) ?_
  · have hcov : W ≤ ⨆ σ : K.Idx 0, K.inter σ := by
      refine K.iSup_eq.ge.trans (iSup_le fun i => ?_)
      exact le_iSup_of_le (idx0 K i) (le_iInf fun _ => le_rfl)
    have hcore : ∀ (a b : K.ι), a < b → ∀ (σ τ : K.Idx 0),
        σ.1 0 = a → τ.1 0 = b → ∀ {O : V.Opens}
        (hOσ : O ≤ K.inter σ) (hOτ : O ≤ K.inter τ),
        O ≤ K.U a ⊓ K.U b →
        (V.presheaf.map (homOfLE hOσ).op).hom (z σ)
          = (V.presheaf.map (homOfLE hOτ).op).hom (z τ) := by
      intro a b hab σ τ hσ hτ O hOσ hOτ hOab
      let ρ : K.Idx 1 := ⟨![a, b], by
        intro c d hcd
        fin_cases c <;> fin_cases d
        · exact (Nat.lt_irrefl 0 hcd).elim
        · exact hab
        · exact (Nat.not_lt_zero 1 hcd).elim
        · exact (Nat.lt_irrefl 1 hcd).elim⟩
      have hρ0 : K.face ρ 0 = τ := altIdx_eq_of_altImg K
        (by rw [altImg_deg0, altImg_deg0, hτ]; rfl)
      have hρ1 : K.face ρ 1 = σ := altIdx_eq_of_altImg K
        (by rw [altImg_deg0, altImg_deg0, hσ]; rfl)
      have hOρ : O ≤ K.inter ρ :=
        le_iInf fun j => by fin_cases j
                            · exact hOab.trans inf_le_left
                            · exact hOab.trans inf_le_right
      have hker := congrFun (LinearMap.mem_ker.mp hz) ρ
      rw [Scheme.OrderedAffineCoverOf.d_apply, Fin.sum_univ_two] at hker
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
        Pi.zero_apply, add_neg_eq_zero] at hker
      have key := congrArg (V.presheaf.map (homOfLE hOρ).op).hom hker
      rw [res_res, res_res,
        altC_at_eq z hρ0 _ hOτ,
        altC_at_eq z hρ1 _ hOσ] at key
      exact key.symm
    have hcompat : TopCat.Presheaf.IsCompatible V.sheaf.1
        (K.inter (i := 0)) z := by
      intro σ τ
      have hOab : K.inter σ ⊓ K.inter τ
          ≤ K.U (σ.1 0) ⊓ K.U (τ.1 0) :=
        inf_le_inf (iInf_le _ 0) (iInf_le _ 0)
      rcases lt_trichotomy (σ.1 0) (τ.1 0) with h | h | h
      · exact hcore _ _ h σ τ rfl rfl inf_le_left inf_le_right hOab
      · have heq : σ = τ := altIdx_eq_of_altImg K
          (by rw [altImg_deg0, altImg_deg0, h])
        subst heq; rfl
      · exact (hcore _ _ h τ σ rfl rfl inf_le_right inf_le_left
          (hOab.trans (inf_comm _ _).le)).symm
    obtain ⟨w, hw, -⟩ := V.sheaf.existsUnique_gluing' (K.inter (i := 0)) W
      (fun σ => homOfLE (K.inter_le_base σ)) hcov z hcompat
    exact ⟨w, funext fun σ => hw σ⟩
  · rintro _ ⟨w, rfl⟩
    refine LinearMap.mem_ker.mpr (funext fun τ => ?_)
    rw [Scheme.OrderedAffineCoverOf.d_apply, Fin.sum_univ_two]
    simp only [Scheme.OrderedAffineCoverOf.aug, LinearMap.pi_apply,
        Scheme.OrderedAffineCoverOf.res_apply,
      res_res, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
      neg_one_smul, Pi.zero_apply, add_neg_cancel]

end Acyclic0

end AlgebraicGeometry.Scheme.OrderedAffineCoverOf.Acyclic

end

universe u

end Scheme_OrderedAffineCoverOf_ker_d_zero_eq_range_aug
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.Scheme_OrderedAffineCoverOf_ker_d_zero_eq_range_aug
open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open Opposite
universe u
open AlgebraicGeometry
    Scheme_OrderedAffineCoverOf_ker_d_zero_eq_range_aug.AlgebraicGeometry in
theorem AlgebraicGeometry.Scheme.OrderedAffineCoverOf.ker_d_zero_eq_range_aug {R : Type
    u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) {W : V.Opens}
    (K : V.OrderedAffineCoverOf W) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    LinearMap.ker (K.d π 0) = LinearMap.range (K.aug π) :=
  Scheme.OrderedAffineCoverOf.Acyclic.affine_acyclic₀ π K
end
end ProofImplementation

end Src_DotTwoNeronPort256

section Src_DotTwoNeronPort295

section ProofImplementation

namespace AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
namespace AbelianSchemePropertyBundle_of_isPullback

open CategoryTheory hiding IsConnected
open CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace P2mKcBundleBC

section Transport

variable {R : Type u} [CommRing R] {A B : Scheme.{u}}
  {fA : A ⟶ Spec (CommRingCat.of R)} {fB : B ⟶ Spec (CommRingCat.of R)}
  (e : A ≅ B) (he : e.hom ≫ fB = fA)

include he in
theorem inv_comp_eq : e.inv ≫ fA = fB := by
  rw [← he, e.inv_hom_id_assoc]

def toB {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (x : SchemeHomOver t fA) : SchemeHomOver
  t fB :=
  ⟨x.1 ≫ e.hom, by rw [Category.assoc, he, x.2]⟩

def ofB {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (y : SchemeHomOver t fB) : SchemeHomOver
  t fA :=
  ⟨y.1 ≫ e.inv, by rw [Category.assoc, inv_comp_eq e he, y.2]⟩

@[local simp] theorem toB_coe {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (x :
  SchemeHomOver t fA) :
    (toB e he x).1 = x.1 ≫ e.hom := rfl

@[local simp] theorem ofB_coe {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (y :
  SchemeHomOver t fB) :
    (ofB e he y).1 = y.1 ≫ e.inv := rfl

@[local simp] theorem toB_ofB {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (y :
  SchemeHomOver t fB) :
    toB e he (ofB e he y) = y :=
  Subtype.ext (by rw [toB_coe, ofB_coe, Category.assoc, e.inv_hom_id, Category.comp_id])

@[local simp] theorem ofB_toB {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (x :
  SchemeHomOver t fA) :
    ofB e he (toB e he x) = x :=
  Subtype.ext (by rw [ofB_coe, toB_coe, Category.assoc, e.hom_inv_id, Category.comp_id])

theorem toB_schemeHomOverComp {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t fA) :
    toB e he (schemeHomOverComp ψ hψ x) = schemeHomOverComp ψ hψ (toB e he x) :=
  Subtype.ext (by
    simp only [toB_coe, GoodReductionJacobian.schemeHomOverComp_coe, Category.assoc])

theorem ofB_schemeHomOverComp {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (y : SchemeHomOver t fB) :
    ofB e he (schemeHomOverComp ψ hψ y) = schemeHomOverComp ψ hψ (ofB e he y) :=
  Subtype.ext (by
    simp only [ofB_coe, GoodReductionJacobian.schemeHomOverComp_coe, Category.assoc])

def transportLaw (G : RelativeGroupLaw R fB) : RelativeGroupLaw R fA where
  mul t x y := ofB e he (G.mul t (toB e he x) (toB e he y))
  one t := ofB e he (G.one t)
  inv t x := ofB e he (G.inv t (toB e he x))
  mul_assoc t x y z := by simp only [toB_ofB, G.mul_assoc]
  one_mul t x := by simp only [toB_ofB, G.one_mul, ofB_toB]
  mul_one t x := by simp only [toB_ofB, G.mul_one, ofB_toB]
  inv_mul_cancel t x := by simp only [toB_ofB, G.inv_mul_cancel]
  mul_natural t t' ψ hψ x y := by
    rw [← ofB_schemeHomOverComp, G.mul_natural t t' ψ hψ, toB_schemeHomOverComp,
      toB_schemeHomOverComp]

end Transport

section Fibres

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
  {R' : Type u} [CommRing R'] {ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R)}
  {A' : Scheme.{u}} {f' : A' ⟶ Spec (CommRingCat.of R')} {g : A' ⟶ A}

theorem connectedSpace_of_field {k : Type u} [Field k] {B : Scheme.{u}} {fk : B ⟶ Spec
  (CommRingCat.of k)}
    (hB : AbelianSchemePropertyBundle k fk) : ConnectedSpace B := by
  obtain ⟨s⟩ : Nonempty ↥(Spec (CommRingCat.of k)) := inferInstance
  have hs : fk.base ⁻¹' {s} = Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  have h := hB.connectedFibres s
  rw [hs] at h
  exact connectedSpace_iff_univ.mpr h

theorem isConnected_fibre (hA : AbelianSchemePropertyBundle R f) (hg : IsPullback g f' f ι)
    (s' : ↥(Spec (CommRingCat.of R'))) : IsConnected (f'.base ⁻¹' {s'}) := by
  let ιk := (Spec (CommRingCat.of R')).fromSpecResidueField s'
  have hk : AbelianSchemePropertyBundle ((Spec (CommRingCat.of R')).residueField s') (pullback.snd
    f (ιk ≫ ι)) :=
    hA.baseChange_of_field (k := (Spec (CommRingCat.of R')).residueField s') (ιk ≫ ι)
  have : ConnectedSpace ↥(pullback f (ιk ≫ ι)) := connectedSpace_of_field hk
  have hsq : IsPullback (pullback.fst f' ιk ≫ g) (pullback.snd f' ιk) f (ιk ≫ ι) :=
    (IsPullback.of_hasPullback f' ιk).paste_horiz hg
  let e : f'.fiber s' ≅ pullback f (ιk ≫ ι) := hsq.isoPullback
  have : ConnectedSpace ↥(f'.fiber s') :=
    (AlgebraicGeometry.Scheme.homeoOfIso e).symm.surjective.connectedSpace
      (AlgebraicGeometry.Scheme.homeoOfIso e).symm.continuous
  rw [← Scheme.Hom.range_fiberι]
  exact isConnected_range (f'.fiberι s').continuous

end Fibres

end P2mKcBundleBC



end AbelianSchemePropertyBundle_of_isPullback
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
end ProofImplementation
section
open AlgebraicCurves
open AlgebraicCurves.Geometry
open AlgebraicCurves.Geometry.AbelianSchemes
open AlgebraicCurves.Geometry.AbelianSchemes.Theorems
open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs.AbelianSchemePropertyBundle_of_isPullback
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

open P2mKcBundleBC in
theorem GoodReductionJacobian.AbelianSchemePropertyBundle.of_isPullback
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (hA : AbelianSchemePropertyBundle R f)
    {R' : Type u} [CommRing R'] {ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R)}
    {A' : Scheme.{u}} {f' : A' ⟶ Spec (CommRingCat.of R')} {g : A' ⟶ A}
    (hg : IsPullback g f' f ι) :
    AbelianSchemePropertyBundle R' f' where
  smooth := MorphismProperty.of_isPullback hg hA.smooth
  proper := MorphismProperty.of_isPullback hg hA.proper
  connectedFibres := isConnected_fibre hA hg
  hasGroupLaw := by
    obtain ⟨L⟩ := hA.hasGroupLaw
    exact ⟨transportLaw hg.isoPullback (hg.isoPullback_hom_snd) (L.baseChange ι)⟩
end

end Src_DotTwoNeronPort295

section Src_DotTwoTamePort018

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian
namespace RelativeGroupLaw

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

def AlgPoints (L : RelativeGroupLaw R f) (_hc : L.IsCommutative) (T : Type u) [CommRing T]
    [Algebra R T] : Type u :=
  Additive (SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f)

namespace AlgPoints

variable {L : RelativeGroupLaw R f} {hc : L.IsCommutative}
variable {T : Type u} [CommRing T] [Algebra R T]

instance instAddCommGroup : AddCommGroup (L.AlgPoints hc T) :=
  @Additive.addCommGroup _ (L.pointCommGroup hc (Spec.map (CommRingCat.ofHom (algebraMap R T))))

instance instInhabited : Inhabited (L.AlgPoints hc T) := ⟨0⟩

def ofPoint (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f) :
    L.AlgPoints hc T := Additive.ofMul x

def toPoint (x : L.AlgPoints hc T) :
    SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f := Additive.toMul x

@[simp] theorem toPoint_ofPoint (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T)))
  f) :
    toPoint (ofPoint x : L.AlgPoints hc T) = x := rfl

@[simp] theorem ofPoint_toPoint (x : L.AlgPoints hc T) : ofPoint (toPoint x) = x := rfl

theorem toPoint_injective : Function.Injective (toPoint : L.AlgPoints hc T → _) :=
  fun _ _ h => h

theorem ofPoint_injective :
    Function.Injective (ofPoint : _ → L.AlgPoints hc T) :=
  fun _ _ h => h

theorem ext {x y : L.AlgPoints hc T} (h : toPoint x = toPoint y) : x = y := h

theorem ext_iff {x y : L.AlgPoints hc T} : x = y ↔ toPoint x = toPoint y :=
  ⟨fun h => h ▸ rfl, ext⟩

def equivPoint : L.AlgPoints hc T ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f
  where
  toFun := toPoint
  invFun := ofPoint
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem equivPoint_apply (x : L.AlgPoints hc T) : equivPoint x = toPoint x := rfl

@[simp] theorem equivPoint_symm_apply
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f) :
    (equivPoint.symm x : L.AlgPoints hc T) = ofPoint x := rfl

theorem toPoint_add (x y : L.AlgPoints hc T) :
    toPoint (x + y) = L.mul _ (toPoint x) (toPoint y) := rfl

theorem toPoint_zero : toPoint (0 : L.AlgPoints hc T) = L.one _ := rfl

theorem toPoint_neg (x : L.AlgPoints hc T) : toPoint (-x) = L.inv _ (toPoint x) := rfl

theorem ofPoint_mul (x y : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f) :
    (ofPoint (L.mul _ x y) : L.AlgPoints hc T) = ofPoint x + ofPoint y := rfl

theorem ofPoint_one : (ofPoint (L.one _) : L.AlgPoints hc T) = 0 := rfl

theorem ofPoint_inv (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f) :
    (ofPoint (L.inv _ x) : L.AlgPoints hc T) = -ofPoint x := rfl

theorem toPoint_nsmul (n : ℕ) (x : L.AlgPoints hc T) :
    toPoint (n • x) = L.nsmul _ n (toPoint x) := by
  induction n with
  | zero => rw [zero_nsmul, nsmul_zero]; rfl
  | succ n ih => rw [succ_nsmul, toPoint_add, ih, nsmul_succ]

theorem ofPoint_nsmul (n : ℕ) (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f)
  :
    (ofPoint (L.nsmul _ n x) : L.AlgPoints hc T) = n • ofPoint x :=
  toPoint_injective (by rw [toPoint_nsmul]; rfl)

theorem toPoint_natCast_zsmul (n : ℕ) (x : L.AlgPoints hc T) :
    toPoint ((n : ℤ) • x) = L.nsmul _ n (toPoint x) := by
  rw [natCast_zsmul, toPoint_nsmul]

theorem nsmul_eq_zero_iff (n : ℕ) (x : L.AlgPoints hc T) :
    n • x = 0 ↔ L.IsTorsionPoint _ n (toPoint x) := by
  rw [isTorsionPoint_def, ← toPoint_nsmul, ← toPoint_zero]
  exact ⟨fun h => by rw [h], fun h => toPoint_injective h⟩

theorem natCast_zsmul_eq_zero_iff (n : ℕ) (x : L.AlgPoints hc T) :
    (n : ℤ) • x = 0 ↔ L.IsTorsionPoint _ n (toPoint x) := by
  rw [natCast_zsmul, nsmul_eq_zero_iff]

theorem toPoint_mem_torsionSubset_iff (n : ℕ) (x : L.AlgPoints hc T) :
    toPoint x ∈ L.torsionSubset _ n ↔ n • x = 0 := by
  rw [mem_torsionSubset, nsmul_eq_zero_iff]

theorem mem_torsionBy_iff (n : ℕ) (x : L.AlgPoints hc T) :
    x ∈ Submodule.torsionBy ℤ (L.AlgPoints hc T) (n : ℤ) ↔ L.IsTorsionPoint _ n (toPoint x) := by
  rw [Submodule.mem_torsionBy_iff, natCast_zsmul_eq_zero_iff]

def torsionByEquiv (n : ℕ) :
    Submodule.torsionBy ℤ (L.AlgPoints hc T) (n : ℤ) ≃
      L.torsionSubset (Spec.map (CommRingCat.ofHom (algebraMap R T))) n where
  toFun x := ⟨toPoint (x : L.AlgPoints hc T), (mem_torsionBy_iff n _).1 x.2⟩
  invFun y := ⟨ofPoint y.1, (mem_torsionBy_iff n _).2 y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem torsionByEquiv_apply_coe (n : ℕ)
    (x : Submodule.torsionBy ℤ (L.AlgPoints hc T) (n : ℤ)) :
    ((torsionByEquiv n x : L.torsionSubset _ n) : SchemeHomOver _ f) =
      toPoint (x : L.AlgPoints hc T) := rfl

@[simp] theorem torsionByEquiv_symm_apply_coe (n : ℕ)
    (y : L.torsionSubset (Spec.map (CommRingCat.ofHom (algebraMap R T))) n) :
    (((torsionByEquiv n).symm y : Submodule.torsionBy ℤ (L.AlgPoints hc T) (n : ℤ)) :
      L.AlgPoints hc T) = ofPoint y.1 := rfl

theorem natCard_torsionBy (n : ℕ) :
    Nat.card (Submodule.torsionBy ℤ (L.AlgPoints hc T) (n : ℤ)) =
      Nat.card (L.torsionSubset (Spec.map (CommRingCat.ofHom (algebraMap R T))) n) :=
  Nat.card_congr (torsionByEquiv n)

section Map

variable {T' : Type u} [CommRing T'] [Algebra R T'] {T'' : Type u} [CommRing T''] [Algebra R T'']

theorem specMap_comp_algebraMap (a : T →ₐ[R] T') :
    Spec.map (CommRingCat.ofHom a.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)) =
      Spec.map (CommRingCat.ofHom (algebraMap R T')) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun r => a.commutes r

def mapPoint (a : T →ₐ[R] T')
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f) :
    SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T'))) f :=
  GoodReductionJacobian.schemeHomOverComp (Spec.map (CommRingCat.ofHom a.toRingHom))
    (specMap_comp_algebraMap a) x

@[simp] theorem mapPoint_coe (a : T →ₐ[R] T')
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f) :
    (mapPoint a x).1 = Spec.map (CommRingCat.ofHom a.toRingHom) ≫ x.1 := rfl

theorem mapPoint_mul (a : T →ₐ[R] T')
    (x y : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f) :
    mapPoint a (L.mul _ x y) = L.mul _ (mapPoint a x) (mapPoint a y) :=
  L.mul_natural _ _ _ (specMap_comp_algebraMap a) _ _

theorem mapPoint_one (a : T →ₐ[R] T') :
    mapPoint (f := f) a (L.one _) = L.one _ :=
  L.one_natural _ _ _ (specMap_comp_algebraMap a)

def map (a : T →ₐ[R] T') : L.AlgPoints hc T →+ L.AlgPoints hc T' :=
  AddMonoidHom.mk' (fun x => ofPoint (mapPoint a (toPoint x))) fun x y => by
    apply toPoint_injective
    change mapPoint a (toPoint (x + y)) = L.mul _ (mapPoint a (toPoint x)) (mapPoint a (toPoint y))
    rw [toPoint_add]
    exact mapPoint_mul a _ _

theorem toPoint_map (a : T →ₐ[R] T') (x : L.AlgPoints hc T) :
    toPoint (map a x) = mapPoint a (toPoint x) := rfl

@[simp] theorem toPoint_map_coe (a : T →ₐ[R] T') (x : L.AlgPoints hc T) :
    (toPoint (map a x)).1 = Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (toPoint x).1 := rfl

theorem map_ofPoint (a : T →ₐ[R] T')
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f) :
    map a (ofPoint x : L.AlgPoints hc T) = ofPoint (mapPoint a x) := rfl

theorem map_id : map (AlgHom.id R T) = AddMonoidHom.id (L.AlgPoints hc T) := by
  refine AddMonoidHom.ext fun x => toPoint_injective (Subtype.ext ?_)
  rw [toPoint_map_coe]
  change Spec.map (CommRingCat.ofHom (RingHom.id T)) ≫ (toPoint x).1 = (toPoint x).1
  rw [CommRingCat.ofHom_id]
  erw [Spec.map_id]
  exact Category.id_comp _

theorem map_comp (a : T →ₐ[R] T') (b : T' →ₐ[R] T'') :
    map (b.comp a) = (map b).comp (map a : L.AlgPoints hc T →+ L.AlgPoints hc T') := by
  refine AddMonoidHom.ext fun x => toPoint_injective (Subtype.ext ?_)
  rw [toPoint_map_coe, AddMonoidHom.comp_apply, toPoint_map_coe, toPoint_map_coe, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem isTorsionPoint_toPoint_map (a : T →ₐ[R] T') (n : ℕ) {x : L.AlgPoints hc T}
    (hx : L.IsTorsionPoint _ n (toPoint x)) : L.IsTorsionPoint _ n (toPoint (map a x)) := by
  rw [← nsmul_eq_zero_iff] at hx ⊢
  rw [← map_nsmul, hx, map_zero]

end Map

instance instDistribMulAction : DistribMulAction (T ≃ₐ[R] T) (L.AlgPoints hc T) where
  smul σ x := map (σ : T →ₐ[R] T) x
  one_smul x := by
    change map ((1 : T ≃ₐ[R] T) : T →ₐ[R] T) x = x
    rw [show ((1 : T ≃ₐ[R] T) : T →ₐ[R] T) = AlgHom.id R T from rfl, map_id]
    rfl
  mul_smul σ τ x := by
    change map ((σ * τ : T ≃ₐ[R] T) : T →ₐ[R] T) x = map (σ : T →ₐ[R] T) (map (τ : T →ₐ[R] T) x)
    rw [show ((σ * τ : T ≃ₐ[R] T) : T →ₐ[R] T) = (σ : T →ₐ[R] T).comp (τ : T →ₐ[R] T) from rfl,
      map_comp]
    rfl
  smul_zero σ := map_zero _
  smul_add σ x y := map_add _ x y

theorem smul_def (σ : T ≃ₐ[R] T) (x : L.AlgPoints hc T) : σ • x = map (σ : T →ₐ[R] T) x := rfl

@[simp] theorem toPoint_smul_coe (σ : T ≃ₐ[R] T) (x : L.AlgPoints hc T) :
    (toPoint (σ • x)).1 = Spec.map (CommRingCat.ofHom (σ : T →ₐ[R] T).toRingHom) ≫ (toPoint x).1 :=
  rfl

theorem smul_ofPoint (σ : T ≃ₐ[R] T)
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f) :
    σ • (ofPoint x : L.AlgPoints hc T) = ofPoint (mapPoint (σ : T →ₐ[R] T) x) := rfl

theorem nsmul_smul_eq_zero (σ : T ≃ₐ[R] T) (n : ℕ) {x : L.AlgPoints hc T} (hx : n • x = 0) :
    n • (σ • x) = 0 := by
  rw [smul_def, ← map_nsmul, hx, map_zero]

section Postcomposition

variable {A' : Scheme.{u}} {f' : A' ⟶ Spec (CommRingCat.of R)}
  {L' : RelativeGroupLaw R f'} {hc' : L'.IsCommutative}

def postcomp (φ : SchemeHomOver f f') (hφ : L.IsHom L' φ)
    (S : Type u) [CommRing S] [Algebra R S] :
    L.AlgPoints hc S →+ L'.AlgPoints hc' S where
  toFun x := ofPoint (NeronModelInfra.schemeHomOverComp (toPoint x) φ)
  map_zero' := toPoint_injective (hφ.one _)
  map_add' x y := toPoint_injective (hφ.mul _ (toPoint x) (toPoint y))

@[simp] theorem toPoint_postcomp_coe (φ : SchemeHomOver f f') (hφ : L.IsHom L' φ)
    (x : L.AlgPoints hc T) :
    (toPoint (postcomp (hc' := hc') φ hφ T x)).val = (toPoint x).val ≫ φ.val := rfl

theorem postcomp_map (φ : SchemeHomOver f f') (hφ : L.IsHom L' φ)
    {T' : Type u} [CommRing T'] [Algebra R T'] (a : T →ₐ[R] T')
    (x : L.AlgPoints hc T) :
    postcomp (hc' := hc') φ hφ T' (map a x) = map a (postcomp φ hφ T x) := by
  apply toPoint_injective
  apply Subtype.ext
  exact Category.assoc _ _ _

end Postcomposition

end AlgPoints

end RelativeGroupLaw
end GoodReductionJacobian

end

end Src_DotTwoTamePort018

section Src_DotTwoTamePort081

namespace ValuationTheory

noncomputable section

open scoped Pointwise

namespace Valuations

theorem algEquiv_smul_valuationSubring_hasExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (σ : L ≃ₐ[K] L) :
    V.valuation.HasExtension (σ • W).valuation := by
  let : V.valuation.HasExtension W.valuation := hW
  have hpullback : ∀ x : K,
      algebraMap K L x ∈ (σ • W).toSubring ↔ x ∈ V.toSubring := by
    intro x
    calc
      algebraMap K L x ∈ (σ • W).toSubring ↔
          algebraMap K L x ∈ (σ • W : ValuationSubring L) :=
        (σ • W).mem_toSubring (algebraMap K L x)
      _ ↔ σ⁻¹ • algebraMap K L x ∈ W :=
        ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem
      _ ↔ algebraMap K L x ∈ W := by
        change σ.symm (algebraMap K L x) ∈ W ↔ algebraMap K L x ∈ W
        rw [σ.symm.commutes]
      _ ↔ x ∈ V := by
        simpa only [ValuationSubring.mem_toSubring,
          ValuationSubring.valuationSubring_valuation] using
          (open ValuationTheory.DiscreteValuationField.Valuation in
            valuationSubring_pullback_of_hasExtension_valuation
              V.valuation W x)
      _ ↔ x ∈ V.toSubring := (V.mem_toSubring x).symm
  apply
    open ValuationTheory.DiscreteValuationField.Valuation in
      hasExtension_valuation_of_valuationSubring_pullback
  intro x
  simpa only [ValuationSubring.mem_toSubring,
    ValuationSubring.valuationSubring_valuation] using hpullback x

theorem algEquiv_smul_valuationSubring_eq_of_unique_extension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (σ : L ≃ₐ[K] L) :
    σ • W = W :=
  huniq (σ • W)
    (algEquiv_smul_valuationSubring_hasExtension V W hW σ)

theorem algEquiv_mem_valuationSubring_iff_of_unique_extension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (σ : L ≃ₐ[K] L) (x : L) :
    σ x ∈ W.toSubring ↔ x ∈ W.toSubring := by
  have hstable :=
    algEquiv_smul_valuationSubring_eq_of_unique_extension V W hW huniq σ
  constructor
  · intro hx
    have : σ x ∈ σ • W := by simpa [hstable] using hx
    exact (ValuationSubring.smul_mem_pointwise_smul_iff
      (g := σ) (S := W) (x := x)).1 this
  · intro hx
    have : σ x ∈ σ • W :=
      ValuationSubring.smul_mem_pointwise_smul σ x W hx
    simpa [hstable] using this

def valuationSubringEquivOfUniqueExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (σ : L ≃ₐ[K] L) : W ≃+* W where
  toFun x := ⟨σ (x : L),
    (algEquiv_mem_valuationSubring_iff_of_unique_extension
      V W hW huniq σ (x : L)).2 x.2⟩
  invFun x := ⟨σ⁻¹ (x : L),
    (algEquiv_mem_valuationSubring_iff_of_unique_extension
      V W hW huniq σ⁻¹ (x : L)).2 x.2⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply (x : L))
  right_inv x := Subtype.ext (σ.apply_symm_apply (x : L))
  map_mul' x y := Subtype.ext (map_mul σ (x : L) (y : L))
  map_add' x y := Subtype.ext (map_add σ (x : L) (y : L))

@[simp]
theorem coe_valuationSubringEquivOfUniqueExtension_apply
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (σ : L ≃ₐ[K] L) (x : W) :
    ((valuationSubringEquivOfUniqueExtension V W hW huniq σ x : W) : L) =
      σ (x : L) :=
  rfl

def residueFieldEquivOfUniqueExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (σ : L ≃ₐ[K] L) :
    IsLocalRing.ResidueField W ≃+* IsLocalRing.ResidueField W :=
  IsLocalRing.ResidueField.mapEquiv
    (valuationSubringEquivOfUniqueExtension V W hW huniq σ)

theorem residueFieldEquivOfUniqueExtension_residue
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (σ : L ≃ₐ[K] L) (x : W) :
    residueFieldEquivOfUniqueExtension V W hW huniq σ
        (IsLocalRing.residue W x) =
      IsLocalRing.residue W
        ⟨σ (x : L),
          (algEquiv_mem_valuationSubring_iff_of_unique_extension
            V W hW huniq σ (x : L)).2 x.2⟩ := by
  change
    IsLocalRing.ResidueField.map
        (valuationSubringEquivOfUniqueExtension V W hW huniq σ : W →+* W)
        (IsLocalRing.residue W x) = _
  rw [IsLocalRing.ResidueField.map_residue]
  congr 1

def valuationSubringMapOfHasExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation) : V →+* W := by
  letI : V.valuation.HasExtension W.valuation := hW
  exact (algebraMap K L).restrict V.toSubring W.toSubring (by
    intro x hx
    exact
      (open ValuationTheory.DiscreteValuationField.Valuation in
        valuationSubring_pullback_of_hasExtension_valuation
          V.valuation W x).2 (by
          simpa only [ValuationSubring.valuationSubring_valuation,
            ValuationSubring.mem_toSubring] using hx))

theorem valuationSubringMapOfHasExtension_isLocalHom
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation) :
    IsLocalHom (valuationSubringMapOfHasExtension V W hW) := by
  let : V.valuation.HasExtension W.valuation := hW
  apply ((IsLocalRing.local_hom_tfae
    (valuationSubringMapOfHasExtension V W hW)).out 5 1).mp
  ext x
  rw [Ideal.mem_comap, W.valuation_lt_one_iff, V.valuation_lt_one_iff]
  change
    W.valuation (algebraMap K L (x : K)) < 1 ↔
      V.valuation (x : K) < 1
  exact
    Valuation.HasExtension.val_map_lt_one_iff
      V.valuation W.valuation (x : K)

def residueFieldMapOfHasExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation) :
    IsLocalRing.ResidueField V →+* IsLocalRing.ResidueField W := by
  letI : IsLocalHom (valuationSubringMapOfHasExtension V W hW) :=
    valuationSubringMapOfHasExtension_isLocalHom V W hW
  exact IsLocalRing.ResidueField.map
    (valuationSubringMapOfHasExtension V W hW)

theorem residueFieldEquivOfUniqueExtension_algebraMap
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    [hW : V.valuation.HasExtension W.valuation]
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (σ : L ≃ₐ[K] L)
    (x : IsLocalRing.ResidueField V) :
    residueFieldEquivOfUniqueExtension V W hW huniq σ
        (residueFieldMapOfHasExtension V W hW x) =
      residueFieldMapOfHasExtension V W hW x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change
    residueFieldEquivOfUniqueExtension V W hW huniq σ
        (IsLocalRing.residue W
          (valuationSubringMapOfHasExtension V W hW a)) =
      IsLocalRing.residue W (valuationSubringMapOfHasExtension V W hW a)
  rw [residueFieldEquivOfUniqueExtension_residue]
  congr 1
  ext
  exact σ.commutes (a : K)

theorem minpoly_residue_eq_of_minpoly_eq_of_unique_extension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Normal K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    [hW : V.valuation.HasExtension W.valuation]
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    {x y : L} (hxy : minpoly K x = minpoly K y)
    (hx : x ∈ W.toSubring) (hy : y ∈ W.toSubring) :
    let : Algebra (IsLocalRing.ResidueField V)
        (IsLocalRing.ResidueField W) :=
      (residueFieldMapOfHasExtension V W hW).toAlgebra
    minpoly (IsLocalRing.ResidueField V)
        (IsLocalRing.residue W ⟨x, hx⟩) =
      minpoly (IsLocalRing.ResidueField V)
        (IsLocalRing.residue W ⟨y, hy⟩) := by
  intro sharedOwner1
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit L).1 hxy
  let e : IsLocalRing.ResidueField W ≃ₐ[IsLocalRing.ResidueField V]
      IsLocalRing.ResidueField W :=
    { residueFieldEquivOfUniqueExtension V W hW huniq σ with
      commutes' := fun z =>
        residueFieldEquivOfUniqueExtension_algebraMap V W huniq σ z }
  have hred :
      e (IsLocalRing.residue W ⟨y, hy⟩) =
        IsLocalRing.residue W ⟨x, hx⟩ := by
    change
      residueFieldEquivOfUniqueExtension V W hW huniq σ
          (IsLocalRing.residue W ⟨y, hy⟩) =
        IsLocalRing.residue W ⟨x, hx⟩
    rw [residueFieldEquivOfUniqueExtension_residue]
    congr 1
    exact Subtype.ext hσ
  rw [← hred]
  exact minpoly.algEquiv_eq e _

end Valuations
end

end ValuationTheory

end Src_DotTwoTamePort081
