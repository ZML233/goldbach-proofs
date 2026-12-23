import Conjectures.Erdos.MerelEndomorphismInvariance
import Conjectures.Erdos.MerelFixedFieldDescent
import Conjectures.Erdos.MerelFrobeniusDegree.C01
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.CategoryTheory.Localization.Monoidal.Braided
import Mathlib.Data.Nat.Factors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Tactic.Set
import Mathlib.Topology.Irreducible
import Mathlib.Topology.NoetherianSpace
import Conjectures.Erdos.MerelMaximalWeil.M009
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M021
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M030
import Conjectures.Erdos.MerelMaximalWeil.M032
import Conjectures.Erdos.MerelMaximalWeil.M033
import Conjectures.Erdos.MerelMaximalWeil.M034

section Src_DotTwoChevalleyPort040

section ProofImplementation

namespace AlgebraicCurves.Geometry.Proofs.IsClosed_singleton_of_ne_genericPoint
open Algebra

universe u v

open CategoryTheory AlgebraicGeometry IsLocalRing Topology

namespace Algebra
namespace IsStandardSmoothOfRelativeDimension
open IsStandardSmoothOfRelativeDimension
end Algebra.IsStandardSmoothOfRelativeDimension
open scoped IsStandardSmoothOfRelativeDimension in
theorem Algebra.IsStandardSmoothOfRelativeDimension.isMaximal_of_isPrime_of_ne_bot
    {k : Type u} [Field k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 k A]
    (q : Ideal A) [hq : q.IsPrime] (hq0 : q ≠ ⊥) : q.IsMaximal := by
  obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal q hq.ne_top
  obtain ⟨_, hdvr⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.isDiscreteValuationRing_localization_atPrime
      (k := k) m
  have hdisj : Disjoint (m.primeCompl : Set A) q := by
    rw [Set.disjoint_left]; intro a ha haq; exact ha (hqm haq)
  have hq' : (q.map (algebraMap A (Localization.AtPrime m))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl _ q hq hdisj
  have hinj := IsLocalization.injective (Localization.AtPrime m) m.primeCompl_le_nonZeroDivisors
  have hq'0 : q.map (algebraMap A (Localization.AtPrime m)) ≠ ⊥ := by
    intro h
    apply hq0
    refine (Submodule.eq_bot_iff _).mpr fun a ha => ?_
    have hmem : algebraMap A (Localization.AtPrime m) a ∈ q.map (algebraMap A _) :=
      Ideal.mem_map_of_mem _ ha
    rw [h, Ideal.mem_bot] at hmem
    exact (injective_iff_map_eq_zero _).mp hinj a hmem
  have hmax' : (q.map (algebraMap A (Localization.AtPrime m))).IsMaximal :=
    Ring.DimensionLEOne.maximalOfPrime hq'0 hq'
  have heq : q.map (algebraMap A (Localization.AtPrime m)) = maximalIdeal _ :=
    IsLocalRing.eq_maximalIdeal hmax'
  have : q = m := by
    refine le_antisymm hqm fun a ha => ?_
    have h1 := IsLocalization.under_map_of_isPrime_disjoint m.primeCompl (Localization.AtPrime m)
      hq hdisj
    have hmem : a ∈ Ideal.comap (algebraMap A (Localization.AtPrime m))
        (q.map (algebraMap A (Localization.AtPrime m))) := by
      rw [Ideal.mem_comap, heq]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime m) m a).mpr ha
    exact h1.le hmem
  exact this ▸ hm

end IsClosed_singleton_of_ne_genericPoint
end Proofs
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Proofs AlgebraicCurves.Geometry.Proofs.IsClosed_singleton_of_ne_genericPoint
universe u v
open CategoryTheory AlgebraicGeometry IsLocalRing Topology
theorem AlgebraicCurve.isClosed_singleton_of_ne_genericPoint
    {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [SmoothOfRelativeDimension 1 c]
    (x : C) (hx : x ≠ genericPoint C) : IsClosed ({x} : Set C) := by
  classical
  rw [← closure_subset_iff_isClosed]
  intro y hy
  obtain ⟨U, hU, V, hV, hyV, hle, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := c) y
  have hxV : x ∈ V := by
    obtain ⟨w, hwV, hwx⟩ := mem_closure_iff.mp hy V V.isOpen hyV
    rw [Set.mem_singleton_iff] at hwx
    exact hwx ▸ hwV
  have hcyU : c.base y ∈ U := hle hyV
  obtain rfl : U = ⊤ := top_le_iff.mp fun w _ => by
    rw [Subsingleton.elim w (c.base y)]; exact hcyU
  let e : K ≃+* Γ(Spec (CommRingCat.of K), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv
  let ψ : K →+* Γ(C, V) := (c.appLE ⊤ V hle).hom.comp e.toRingHom
  have hψ : ψ.IsStandardSmoothOfRelativeDimension 1 :=
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 _ e hstd
  let : Algebra K Γ(C, V) := ψ.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 K Γ(C, V) :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mp hψ
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  set qx := hV.primeIdealOf ⟨x, hxV⟩ with hqx
  set qy := hV.primeIdealOf ⟨y, hyV⟩ with hqy
  have hspec : (⟨x, hxV⟩ : V) ⤳ ⟨y, hyV⟩ :=
    Topology.IsInducing.subtypeVal.specializes_iff.mp (specializes_iff_mem_closure.mpr hy)
  have hle' : qx.asIdeal ≤ qy.asIdeal :=
    (PrimeSpectrum.le_iff_specializes qx qy).mpr (hspec.map hV.isoSpec.hom.base.hom.continuous)
  have hinj : Function.Injective (hV.isoSpec.hom.base) := (Scheme.homeoOfIso hV.isoSpec).injective
  have hqx0 : qx.asIdeal ≠ ⊥ := by
    intro h0
    apply hx
    have h1 : qx = genericPoint (Spec Γ(C, V)) := by
      rw [genericPoint_eq_bot_of_affine]; exact PrimeSpectrum.ext h0
    rw [← hV.primeIdealOf_genericPoint] at h1
    exact congrArg Subtype.val (hinj h1)
  have hqxmax : qx.asIdeal.IsMaximal :=
    Algebra.IsStandardSmoothOfRelativeDimension.isMaximal_of_isPrime_of_ne_bot (k := K) _ hqx0
  have hqq : qx = qy := PrimeSpectrum.ext (hqxmax.eq_of_le qy.isPrime.ne_top hle')
  have hxy : (⟨x, hxV⟩ : V) = ⟨y, hyV⟩ := hinj hqq
  rw [Set.mem_singleton_iff]
  exact (congrArg Subtype.val hxy).symm
end
end ProofImplementation

end Src_DotTwoChevalleyPort040

section Src_DotTwoCoprimeSplitResultantDraft

open scoped BigOperators
open Polynomial

namespace DotTwoCoprimeSplitResultant

open DotTwoConvolutionGrid DotTwoDegreeMeasure

noncomputable def splitPolynomial {K : Type*} [CommRing K] {m : ℕ}
    (a : Fin (m + 1) → K) : K[X] :=
  C (a 0) * ∏ k : Fin m, (X - C (a k.succ))

private theorem map_splitPolynomial {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {m : ℕ} (a : Fin (m + 1) → R) :
    (splitPolynomial a).map f = splitPolynomial (f ∘ a) := by
  simp [splitPolynomial, Polynomial.map_prod]

private theorem natDegree_splitPolynomial {K : Type*} [CommRing K] [IsDomain K] {m : ℕ}
    (a : Fin (m + 1) → K) (ha : a 0 ≠ 0) :
    (splitPolynomial a).natDegree = m := by
  rw [splitPolynomial, Polynomial.natDegree_C_mul ha,
    Polynomial.natDegree_prod_of_monic (s := Finset.univ)
      (f := fun i : Fin m => X - C (a i.succ))
      (h := fun i _ => Polynomial.monic_X_sub_C (a i.succ))]
  simp

private theorem exists_splitPolynomial {K : Type*} [Field K] [IsAlgClosed K] {m : ℕ}
    (f : K[X]) (hf : f.natDegree = m) : ∃ a : Fin (m + 1) → K, f = splitPolynomial a := by
  have hc : f.roots.card = m := by rw [IsAlgClosed.card_roots_eq_natDegree, hf]
  let l := f.roots.toList
  have hl : l.length = m := by rw [show l = f.roots.toList from rfl, Multiset.length_toList, hc]
  let a : Fin m → K := fun i => l.get (Fin.cast hl.symm i)
  refine ⟨Fin.cons f.leadingCoeff a, ?_⟩
  unfold splitPolynomial
  simp only [Fin.cons_zero, Fin.cons_succ]
  conv_lhs => rw [(IsAlgClosed.splits f).eq_prod_roots]
  congr 1
  have he : ∏ i : Fin m, (X - C (l.get (Fin.cast hl.symm i))) =
      (l.map fun b => X - C b).prod := by
    rw [← List.prod_ofFn]
    congr 1
    refine List.ext_get (by simp [hl]) (fun i h1 h2 => ?_)
    simp
  rw [show a = (fun i => l.get (Fin.cast hl.symm i)) from rfl, he]
  exact (Multiset.prod_map_toList f.roots (fun b => X - C b)).symm

private noncomputable def genericSplit (m : ℕ) :
    (MvPolynomial (Fin (m + 1)) ℚ)[X] := splitPolynomial MvPolynomial.X

private noncomputable def splitPullback {m : ℕ} (F : MvPolynomial (Fin (m + 1)) ℚ) :
    MvPolynomial (Fin (m + 1)) ℚ :=
  MvPolynomial.aeval (fun j : Fin (m + 1) => (genericSplit m).coeff j.val) F

private theorem aeval_splitPullback {m : ℕ} (F : MvPolynomial (Fin (m + 1)) ℚ)
    {K : Type*} [CommRing K] [Algebra ℚ K] (a : Fin (m + 1) → K) :
    MvPolynomial.aeval a (splitPullback F) =
      MvPolynomial.aeval (fun j : Fin (m + 1) => (splitPolynomial a).coeff j.val) F := by
  let f : MvPolynomial (Fin (m + 1)) ℚ →+* K := (MvPolynomial.aeval a).toRingHom
  have hv : f ∘ MvPolynomial.X = a := funext (MvPolynomial.aeval_X a)
  have hm : (genericSplit m).map f = splitPolynomial a := by
    rw [genericSplit, map_splitPolynomial f, hv]
  rw [splitPullback, MvPolynomial.comp_aeval_apply, ← hm]
  simp only [Polynomial.coeff_map]
  rfl

private theorem coeff_fromCoefficients_fin {K : Type*} [Semiring K] {m : ℕ}
    (a : Fin (m + 1) → K) (i : Fin (m + 1)) :
    (fromCoefficients a).coeff i.val = a i := by
  classical
  unfold fromCoefficients
  rw [← Polynomial.ofFn_eq_sum_monomial, Polynomial.ofFn_coeff_eq_val_of_lt _ i.isLt]

theorem eq_zero_of_eval_split_progression {m : ℕ} (q : ℕ) (hq : 0 < q)
    (F : MvPolynomial (Fin (m + 1)) ℚ)
    (hF : ∀ a : Fin (m + 1) → ℕ,
      MvPolynomial.eval
        (fun j => (((splitPolynomial (progressionInt q a)).coeff j.val : ℤ) : ℚ)) F = 0) :
    F = 0 := by
  classical
  have hG : splitPullback F = 0 := by
    apply DotTwoSeparatePolynomialGrid.eq_of_eval_eq_on_progression q hq
    intro a
    change MvPolynomial.aeval (progression q a) (splitPullback F) = _
    rw [aeval_splitPullback, map_zero]
    have ha : ((Int.castRingHom ℚ) ∘ progressionInt q a) = progression q a := by
      funext i
      simp [progressionInt, progression]
    have hm := map_splitPolynomial (Int.castRingHom ℚ) (progressionInt q a)
    rw [ha] at hm
    rw [← hm]
    simpa only [Polynomial.coeff_map, Int.coe_castRingHom, MvPolynomial.aeval_eq_eval] using hF a
  apply DotTwoSeparatePolynomialGrid.eq_of_eval_eq_on_progression 1 (by decide)
  intro x
  let a := progression 1 x
  let K := AlgebraicClosure ℚ
  let R : K[X] := fromCoefficients (fun j => algebraMap ℚ K (a j))
  have hc (j : Fin (m + 1)) : R.coeff j.val = algebraMap ℚ K (a j) :=
    coeff_fromCoefficients_fin _ j
  have ha : a (Fin.last m) ≠ 0 := by
    have hp : (0 : ℚ) < 1 + (1 : ℚ) * (x (Fin.last m) : ℚ) := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg zero_le_one (Nat.cast_nonneg _))
    simpa only [a, progression, Nat.cast_one] using ne_of_gt hp
  have hm : R.natDegree = m := by
    refine le_antisymm (natDegree_fromCoefficients_le _) (Polynomial.le_natDegree_of_ne_zero ?_)
    have hn : R.coeff (Fin.last m).val ≠ 0 := by
      rw [hc]
      exact fun e => ha ((FaithfulSMul.algebraMap_injective ℚ K) (by simpa using e))
    simpa only [Fin.val_last] using hn
  obtain ⟨b, hb⟩ := exists_splitPolynomial R hm
  have hh := aeval_splitPullback F b
  rw [hG, map_zero, ← hb] at hh
  have hmap : algebraMap ℚ K (MvPolynomial.eval a F) =
      MvPolynomial.aeval (fun j => R.coeff j.val) F := by
    simpa only [hc, Algebra.ofId_apply, MvPolynomial.aeval_eq_eval] using
      MvPolynomial.comp_aeval_apply a (Algebra.ofId ℚ K) F
  have hzero : algebraMap ℚ K (MvPolynomial.eval a F) = 0 := hmap.trans hh.symm
  change MvPolynomial.eval (progression 1 x) F = MvPolynomial.eval (progression 1 x) 0
  rw [map_zero]
  change MvPolynomial.eval a F = 0
  apply FaithfulSMul.algebraMap_injective ℚ K
  simpa only [map_zero] using hzero

noncomputable def resultantCoefficients (P : ℚ[X]) (m : ℕ) :
    MvPolynomial (Fin (m + 1)) ℚ :=
  (P.map MvPolynomial.C).resultant (fromCoefficients MvPolynomial.X) P.natDegree m

theorem eval_resultantCoefficients (P : ℚ[X]) {m : ℕ} (a : Fin (m + 1) → ℤ) :
    MvPolynomial.eval (fun j => (a j : ℚ)) (resultantCoefficients P m) =
      P.resultant ((fromCoefficients a).map (Int.castRingHom ℚ)) P.natDegree m := by
  let f := MvPolynomial.eval (fun j => (a j : ℚ))
  have hP : (P.map MvPolynomial.C).map f = P := by
    rw [Polynomial.map_map]
    have hc : f.comp MvPolynomial.C = RingHom.id ℚ := by
      ext t
      simp [f]
    rw [hc, Polynomial.map_id]
  have ha : (fromCoefficients MvPolynomial.X).map f =
      (fromCoefficients a).map (Int.castRingHom ℚ) := by
    simp [fromCoefficients, Polynomial.map_sum, Polynomial.map_monomial, f]
  change f ((P.map MvPolynomial.C).resultant (fromCoefficients MvPolynomial.X) P.natDegree m) = _
  rw [← Polynomial.resultant_map_map, hP, ha]

set_option maxHeartbeats 800000 in
theorem resultant_splitPolynomial {K : Type*} [Field K] {m : ℕ}
    (P : K[X]) (he : Even P.natDegree) (a : Fin (m + 1) → K) :
    P.resultant (splitPolynomial a) P.natDegree m =
      a 0 ^ P.natDegree * ∏ i : Fin m, P.eval (a i.succ) := by
  classical
  let Q : Fin m → K[X] := fun i => X - C (a i.succ)
  have hQ (i : Fin m) : (Q i).Monic := Polynomial.monic_X_sub_C (a i.succ)
  have hQi (i : Fin m) : (Q i).natDegree = 1 := Polynomial.natDegree_X_sub_C (a i.succ)
  have hd : (∏ i : Fin m, Q i).natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic (s := Finset.univ) (f := Q) (h := fun i _ => hQ i)]
    simp only [hQi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_id]
  have hLC (i : Fin m) : (Q i).leadingCoeff = 1 := (hQ i).leadingCoeff
  have hn : (∏ i : Fin m, (Q i).leadingCoeff) ≠ 0 := by simp [hLC]
  have hProd : P.resultant (∏ i : Fin m, Q i) P.natDegree (∏ i : Fin m, Q i).natDegree =
      ∏ i : Fin m, P.resultant (Q i) P.natDegree (Q i).natDegree :=
    Polynomial.resultant_prod_right (s := Finset.univ) (f := P) (g := Q)
      (m := P.natDegree) (hm := le_rfl) (hg := hn)
  have hLine (i : Fin m) : P.resultant (Q i) P.natDegree (Q i).natDegree = P.eval (a i.succ) := by
    rw [hQi i]
    change P.resultant (X - C (a i.succ)) P.natDegree 1 = _
    rw [Polynomial.resultant_X_sub_C_right P P.natDegree (a i.succ) le_rfl,
      he.neg_one_pow, one_mul]
  rw [hd] at hProd
  rw [splitPolynomial, Polynomial.resultant_C_mul_right]
  change a 0 ^ P.natDegree * P.resultant (∏ i : Fin m, Q i) P.natDegree m = _
  rw [hProd]
  simp only [hLine]

theorem integerDegree_eq_resultant_of_split_grid
    (D : Family) {δ : ℤ[X] → ℚ} (hD : Computes D δ)
    (q : ℕ) (hq : 0 < q) (P : ℚ[X]) (hEven : Even P.natDegree)
    (hSplit : ∀ (m : ℕ) (a : Fin (m + 1) → ℕ),
      δ (splitPolynomial (progressionInt q a)) =
        progression q a 0 ^ P.natDegree * ∏ i : Fin m, P.eval (progression q a i.succ))
    (h : ℤ[X]) : δ h = P.resultant (h.map (Int.castRingHom ℚ)) := by
  classical
  let m := h.natDegree
  have hd : D m = resultantCoefficients P m := by
    rw [← sub_eq_zero]
    apply eq_zero_of_eval_split_progression q hq
    intro a
    let f : ℤ[X] := splitPolynomial (progressionInt q a)
    have hf0 : progressionInt q a 0 ≠ 0 := by
      intro e
      have h := congrArg (Int.castRingHom ℚ) e
      have hn : (0 : ℚ) < progression q a 0 := by
        exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg _))
      exact (ne_of_gt hn) (by simpa [progressionInt, progression] using h)
    have hfm : f.natDegree = m := natDegree_splitPolynomial _ hf0
    have hmap : f.map (Int.castRingHom ℚ) = splitPolynomial (progression q a) := by
      change (splitPolynomial (progressionInt q a)).map (Int.castRingHom ℚ) = _
      rw [map_splitPolynomial]
      congr 1
      funext i
      simp [progressionInt, progression]
    change MvPolynomial.eval (fun j : Fin (m + 1) => (f.coeff j.val : ℚ))
      (D m - resultantCoefficients P m) = 0
    rw [map_sub, hD m, fromCoefficients_coeff f hfm.le, eval_resultantCoefficients,
      fromCoefficients_coeff f hfm.le, hmap, resultant_splitPolynomial P hEven, sub_eq_zero]
    exact hSplit m a
  have he := hD m (fun i : Fin (m + 1) => h.coeff i.val)
  rw [hd, eval_resultantCoefficients, fromCoefficients_coeff h le_rfl] at he
  rw [Polynomial.natDegree_map_eq_of_injective
    (Int.cast_injective : Function.Injective (Int.castRingHom ℚ)) h]
  exact he.symm

end DotTwoCoprimeSplitResultant

end Src_DotTwoCoprimeSplitResultantDraft

section Src_DotTwoIdentityNYLL07

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian
namespace RelativeGroupLaw

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

abbrev baseResidueField (s : (Spec (CommRingCat.of R) : Scheme.{u})) : Type u :=
  (Spec (CommRingCat.of R)).residueField s

abbrev basePointInclusion (s : (Spec (CommRingCat.of R) : Scheme.{u})) :
    Spec (CommRingCat.of (baseResidueField s)) ⟶ Spec (CommRingCat.of R) :=
  (Spec (CommRingCat.of R)).fromSpecResidueField s

abbrev fibreScheme (f : A ⟶ Spec (CommRingCat.of R)) (s : (Spec (CommRingCat.of R) : Scheme.{u})) :
    Scheme.{u} :=
  pullback f (basePointInclusion s)

abbrev fibreStr (f : A ⟶ Spec (CommRingCat.of R)) (s : (Spec (CommRingCat.of R) : Scheme.{u})) :
    fibreScheme f s ⟶ Spec (CommRingCat.of (baseResidueField s)) :=
  pullback.snd f (basePointInclusion s)

variable (s : (Spec (CommRingCat.of R) : Scheme.{u}))

theorem fibreScheme_eq_fiber : fibreScheme f s = f.fiber s := rfl

theorem fibreStr_eq_fiberToSpecResidueField :
    fibreStr f s = f.fiberToSpecResidueField s := rfl

def fibrePointToBase {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))}
    (x : SchemeHomOver t' (fibreStr f s)) : SchemeHomOver (t' ≫ basePointInclusion s) f :=
  ⟨x.1 ≫ pullback.fst f (basePointInclusion s), by
    rw [Category.assoc, pullback.condition, ← Category.assoc, x.2]⟩

def fibrePointOfBase {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))}
    (y : SchemeHomOver (t' ≫ basePointInclusion s) f) : SchemeHomOver t' (fibreStr f s) :=
  ⟨pullback.lift y.1 t' y.2, pullback.lift_snd _ _ _⟩
@[simp]
theorem fibrePointToBase_coe {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))}
    (x : SchemeHomOver t' (fibreStr f s)) :
    (fibrePointToBase s x).1 = x.1 ≫ pullback.fst f (basePointInclusion s) :=
  rfl
@[simp]
theorem fibrePointOfBase_coe {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))}
    (y : SchemeHomOver (t' ≫ basePointInclusion s) f) :
    (fibrePointOfBase s y).1 = pullback.lift y.1 t' y.2 :=
  rfl
@[simp]
theorem fibrePointToBase_ofBase {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of (baseResidueField
  s))}
    (y : SchemeHomOver (t' ≫ basePointInclusion s) f) :
    fibrePointToBase s (fibrePointOfBase s y) = y :=
  Subtype.ext (pullback.lift_fst _ _ _)
@[simp]
theorem fibrePointOfBase_toBase {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of (baseResidueField
  s))}
    (x : SchemeHomOver t' (fibreStr f s)) :
    fibrePointOfBase s (fibrePointToBase s x) = x := by
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [fibrePointOfBase_coe, pullback.lift_fst, fibrePointToBase_coe]
  · rw [fibrePointOfBase_coe, pullback.lift_snd]
    exact x.2.symm

def fibrePointEquiv {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))) :
    SchemeHomOver t' (fibreStr f s) ≃ SchemeHomOver (t' ≫ basePointInclusion s) f where
  toFun := fibrePointToBase s
  invFun := fibrePointOfBase s
  left_inv := fibrePointOfBase_toBase s
  right_inv := fibrePointToBase_ofBase s

theorem fibrePointToBase_schemeHomOverComp {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of (baseResidueField s)))
    (t' : T' ⟶ Spec (CommRingCat.of (baseResidueField s))) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t (fibreStr f s)) :
    fibrePointToBase s (schemeHomOverComp ψ hψ x) =
      schemeHomOverComp ψ (by rw [← Category.assoc, hψ]) (fibrePointToBase s x) :=
  Subtype.ext (Category.assoc _ _ _)

def fibre (G : RelativeGroupLaw R f) : RelativeGroupLaw (baseResidueField s) (fibreStr f s) where
  mul t' x y := fibrePointOfBase s (G.mul _ (fibrePointToBase s x) (fibrePointToBase s y))
  one t' := fibrePointOfBase s (G.one _)
  inv t' x := fibrePointOfBase s (G.inv _ (fibrePointToBase s x))
  mul_assoc t' x y z := by
    simp only [fibrePointToBase_ofBase, G.mul_assoc]
  one_mul t' x := by
    simp only [fibrePointToBase_ofBase, G.one_mul, fibrePointOfBase_toBase]
  mul_one t' x := by
    simp only [fibrePointToBase_ofBase, G.mul_one, fibrePointOfBase_toBase]
  inv_mul_cancel t' x := by
    simp only [fibrePointToBase_ofBase, G.inv_mul_cancel]
  mul_natural t t' ψ hψ x y := by
    apply Subtype.ext
    apply pullback.hom_ext
    · rw [schemeHomOverComp_coe, fibrePointOfBase_coe, fibrePointOfBase_coe, Category.assoc,
        pullback.lift_fst,
        pullback.lift_fst]
      have h := congrArg Subtype.val
        (G.mul_natural (t ≫ basePointInclusion s) (t' ≫ basePointInclusion s) ψ
          (by rw [← Category.assoc, hψ]) (fibrePointToBase s x) (fibrePointToBase s y))
      rw [schemeHomOverComp_coe] at h
      rw [h, ← fibrePointToBase_schemeHomOverComp, ← fibrePointToBase_schemeHomOverComp]
    · rw [schemeHomOverComp_coe, fibrePointOfBase_coe, fibrePointOfBase_coe, Category.assoc,
        pullback.lift_snd,
        pullback.lift_snd]
      exact hψ
@[simp]
theorem fibre_mul (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))) (x y : SchemeHomOver t' (fibreStr f s)) :
    (G.fibre s).mul t' x y = fibrePointOfBase s (G.mul _ (fibrePointToBase s x) (fibrePointToBase s
      y)) :=
  rfl
@[simp]
theorem fibre_one (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))) :
    (G.fibre s).one t' = fibrePointOfBase s (G.one _) :=
  rfl
@[simp]
theorem fibre_inv (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))) (x : SchemeHomOver t' (fibreStr f s)) :
    (G.fibre s).inv t' x = fibrePointOfBase s (G.inv _ (fibrePointToBase s x)) :=
  rfl

end RelativeGroupLaw
end GoodReductionJacobian

end

end Src_DotTwoIdentityNYLL07

section Src_DotTwoImageNYLL03

section ProofImplementation

namespace AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
namespace RelativeGroupLaw_schemeNsmul_comp_eq_comp_schemeNsmul_of_hom

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace S17Glue

theorem mono_iff_forall_injective_schemeHomOverComp
    {B Y X : Scheme.{u}} {g : Y ⟶ B} {f : X ⟶ B} (u : SchemeHomOver g f) :
    Mono u.1 ↔ ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ B),
      Function.Injective (fun x : SchemeHomOver t g => NeronModelInfra.schemeHomOverComp x u) := by
  constructor
  · intro hm T t x y hxy
    apply Subtype.ext
    have h := congrArg Subtype.val hxy
    simp only [NeronModelInfra.schemeHomOverComp_coe] at h
    exact (cancel_mono u.1).mp h
  · intro h
    refine ⟨fun {T} a b hab => ?_⟩
    have hb : b ≫ g = a ≫ g := by
      rw [← u.2, ← Category.assoc, ← hab, Category.assoc]
    have key := @h T (a ≫ g) ⟨a, rfl⟩ ⟨b, hb⟩ (Subtype.ext (by simpa using hab))
    exact congrArg Subtype.val key

section Hom
variable {R : Type u} [CommRing R]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB : RelativeGroupLaw R g)
    {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (u : SchemeHomOver g f)
    (hu : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t g),
      NeronModelInfra.schemeHomOverComp (LB.mul t x y) u =
        L.mul t (NeronModelInfra.schemeHomOverComp x u) (NeronModelInfra.schemeHomOverComp y u))

include hu in
theorem hom_one {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    NeronModelInfra.schemeHomOverComp (LB.one t) u = L.one t := by
  set a := NeronModelInfra.schemeHomOverComp (LB.one t) u with ha
  have haa : L.mul t a a = a := by
    rw [ha, ← hu, LB.one_mul]
  calc a = L.mul t (L.one t) a := (L.one_mul t a).symm
    _ = L.mul t (L.mul t (L.inv t a) a) a := by rw [L.inv_mul_cancel]
    _ = L.mul t (L.inv t a) (L.mul t a a) := L.mul_assoc t _ _ _
    _ = L.mul t (L.inv t a) a := by rw [haa]
    _ = L.one t := L.inv_mul_cancel t a
include hu in
theorem hom_nsmul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ)
    (x : SchemeHomOver t g) :
    NeronModelInfra.schemeHomOverComp (LB.nsmul t n x) u =
      L.nsmul t n (NeronModelInfra.schemeHomOverComp x u) := by
  induction n with
  | zero => simpa using hom_one LB L u hu t
  | succ n ih => rw [LB.nsmul_succ, L.nsmul_succ, hu, ih]
omit hu in
theorem nsmul_coe_eq_comp_schemeNsmul {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (n : ℕ) (x : SchemeHomOver t f) :
    (L.nsmul t n x).1 = x.1 ≫ L.schemeNsmul n := by
  have h : GoodReductionJacobian.schemeHomOverComp x.1 x.2 (L.nsmul f n RelativeGroupLaw.idPoint)
      = L.nsmul t n (GoodReductionJacobian.schemeHomOverComp x.1 x.2 RelativeGroupLaw.idPoint) :=
    L.nsmul_natural f t x.1 x.2 n RelativeGroupLaw.idPoint
  have hid : GoodReductionJacobian.schemeHomOverComp x.1 x.2 (RelativeGroupLaw.idPoint (f := f)) =
    x :=
    Subtype.ext (Category.comp_id x.1)
  rw [hid] at h
  exact (congrArg Subtype.val h).symm
include hu in
theorem schemeNsmul_comp (n : ℕ) : LB.schemeNsmul n ≫ u.1 = u.1 ≫ L.schemeNsmul n := by
  have h := hom_nsmul LB L u hu g n RelativeGroupLaw.idPoint
  have hid : NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.idPoint (f := g)) u = ⟨u.1, u.2⟩ :=
    Subtype.ext (Category.id_comp u.1)
  rw [hid] at h
  have h1 := congrArg Subtype.val h
  rw [NeronModelInfra.schemeHomOverComp_coe, nsmul_coe_eq_comp_schemeNsmul L n ⟨u.1, u.2⟩] at h1
  exact h1
include hu in
theorem schemeNsmul_comp_eq_comp_schemeNsmul_of_hom :
    (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
        NeronModelInfra.schemeHomOverComp (LB.one t) u = L.one t) ∧
    (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t g),
        NeronModelInfra.schemeHomOverComp (LB.nsmul t n x) u =
          L.nsmul t n (NeronModelInfra.schemeHomOverComp x u)) ∧
    (∀ n : ℕ, LB.schemeNsmul n ≫ u.1 = u.1 ≫ L.schemeNsmul n) :=
  ⟨fun t => hom_one LB L u hu t, fun t n x => hom_nsmul LB L u hu t n x,
    fun n => schemeNsmul_comp LB L u hu n⟩
include hu in
theorem isFinite_schemeNsmul_of_isFinite_hom (hufin : IsFinite u.1) (n : ℕ)
    (hfin : IsFinite (L.schemeNsmul n)) : IsFinite (LB.schemeNsmul n) := by
  have := hufin; have := hfin
  have : IsFinite (LB.schemeNsmul n ≫ u.1) := by
    rw [schemeNsmul_comp LB L u hu n]; infer_instance
  have : IsSeparated u.1 := inferInstance
  exact IsFinite.of_comp (LB.schemeNsmul n) u.1
omit hu in
theorem one_coe_eq_comp_one {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    (L.one t).1 = t ≫ (L.one (𝟙 (Spec (CommRingCat.of R)))).1 := by
  have h : GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) (L.one (𝟙 _)) = L.one t :=
    L.one_natural (𝟙 _) t t (Category.comp_id t)
  exact (congrArg Subtype.val h).symm
omit hu LB in
theorem exists_schemeHomOver_pullback_unit_equiv_ker :
    ∃ e : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
        SchemeHomOver t (pullback.snd u.1 (L.one (𝟙 (Spec (CommRingCat.of R)))).1) ≃
          {x : SchemeHomOver t g // NeronModelInfra.schemeHomOverComp x u = L.one t},
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (y : SchemeHomOver t (pullback.snd u.1 (L.one (𝟙 (Spec (CommRingCat.of R)))).1)),
        ((e t y : {_x : SchemeHomOver t g // _}) : SchemeHomOver t g).1 =
          y.1 ≫ pullback.fst u.1 (L.one (𝟙 (Spec (CommRingCat.of R)))).1 := by
  refine ⟨fun {T} t =>
    { toFun := fun y => ⟨⟨y.1 ≫ pullback.fst u.1 (L.one (𝟙 (Spec (CommRingCat.of R)))).1, by
          have h1 : pullback.fst u.1 (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ g =
              pullback.fst u.1 (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ u.1 ≫ f := by rw [u.2]
          rw [Category.assoc, h1, ← Category.assoc (pullback.fst _ _), pullback.condition,
            Category.assoc, (L.one (𝟙 (Spec (CommRingCat.of R)))).2, Category.comp_id, y.2]⟩, by
          apply Subtype.ext
          rw [NeronModelInfra.schemeHomOverComp_coe, one_coe_eq_comp_one L t, Category.assoc,
            pullback.condition, ← Category.assoc, y.2]⟩
      invFun := fun x => ⟨pullback.lift x.1.1 t (by
          have hx := congrArg Subtype.val x.2
          rw [NeronModelInfra.schemeHomOverComp_coe, one_coe_eq_comp_one L t] at hx
          exact hx), pullback.lift_snd _ _ _⟩
      left_inv := fun y => by
        apply Subtype.ext
        apply pullback.hom_ext
        · exact pullback.lift_fst _ _ _
        · rw [pullback.lift_snd]; exact y.2.symm
      right_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext
        exact pullback.lift_fst _ _ _ }, fun {T} t y => rfl⟩

end Hom

theorem injective_schemeHomOverComp_of_mono_genericFibreRestrict
    (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
    (u : SchemeHomOver g f) [Mono (genericFibreRestrict R K f g u).1]
    {T : Scheme.{u}} (tK : T ⟶ Spec (CommRingCat.of K)) :
    Function.Injective (fun x : SchemeHomOver (tK ≫ specGenericFibreInclusion R K) g =>
      NeronModelInfra.schemeHomOverComp x u) := by
  intro x y hxy
  have h := congrArg Subtype.val hxy
  simp only [NeronModelInfra.schemeHomOverComp_coe] at h
  let lx : T ⟶ pullback g (specGenericFibreInclusion R K) := pullback.lift x.1 tK x.2
  let ly : T ⟶ pullback g (specGenericFibreInclusion R K) := pullback.lift y.1 tK y.2
  have key : lx ≫ (genericFibreRestrict R K f g u).1 = ly ≫ (genericFibreRestrict R K f g u).1 := by
    apply pullback.hom_ext
    · simp only [genericFibreRestrict, Category.assoc, pullback.lift_fst]
      rw [← Category.assoc, ← Category.assoc, pullback.lift_fst, pullback.lift_fst, h]
    · simp only [genericFibreRestrict, Category.assoc, pullback.lift_snd]
      rw [pullback.lift_snd, pullback.lift_snd]
  have hl : lx = ly := (cancel_mono _).mp key
  apply Subtype.ext
  have := congrArg (fun m => m ≫ pullback.fst g (specGenericFibreInclusion R K)) hl
  simp only [lx, ly, pullback.lift_fst] at this
  exact this

end S17Glue

end RelativeGroupLaw_schemeNsmul_comp_eq_comp_schemeNsmul_of_hom
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.AbelianSchemes AlgebraicCurves.Geometry.AbelianSchemes.Theorems AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs.RelativeGroupLaw_schemeNsmul_comp_eq_comp_schemeNsmul_of_hom
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
theorem GoodReductionJacobian.RelativeGroupLaw.schemeNsmul_comp_eq_comp_schemeNsmul_of_hom
    {R : Type u} [CommRing R]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB : RelativeGroupLaw R g)
    {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (u : SchemeHomOver g f)
    (hu : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t g),
      NeronModelInfra.schemeHomOverComp (LB.mul t x y) u =
        L.mul t (NeronModelInfra.schemeHomOverComp x u) (NeronModelInfra.schemeHomOverComp y u)) :
    (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
        NeronModelInfra.schemeHomOverComp (LB.one t) u = L.one t) ∧
    (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t g),
        NeronModelInfra.schemeHomOverComp (LB.nsmul t n x) u =
          L.nsmul t n (NeronModelInfra.schemeHomOverComp x u)) ∧
    (∀ n : ℕ, LB.schemeNsmul n ≫ u.1 = u.1 ≫ L.schemeNsmul n) :=
  S17Glue.schemeNsmul_comp_eq_comp_schemeNsmul_of_hom LB L u hu
end
end ProofImplementation

end Src_DotTwoImageNYLL03

section Src_DotTwoMultiplicationNonzeroDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open MerelFD.Intersection MerelFD.Polarization MerelFD.Seesaw MerelFD.Cube
open scoped CategoryTheory.MonObj

namespace DotTwoMerel.MultiplicationNonzeroDraft

noncomputable section

universe u

def ofRelativeLaw {k : Type u} [CommRing k] {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
    (hc : L.IsCommutative) : PointLaw (Over.mk f) := by
  let _ : GrpObj (Over.mk f) := L.grpObjOverMk
  let _ : IsCommMonObj (Over.mk f) := L.isCommMonObj_grpObjOverMk_iff_mul_comm.mpr hc
  refine ⟨fun T => (inferInstance : AddCommGroup (Additive (T ⟶ Over.mk f))), ?_⟩
  intro T Z v x y
  change v ≫ (x * y) = (v ≫ x) * (v ≫ y)
  exact MonObj.comp_mul v x y

theorem relative_mul_comparison {k : Type u} [CommRing k] {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
    (hc : L.IsCommutative) (n : ℕ) :
    let _ := (ofRelativeLaw L hc).group (Over.mk f)
    overHomEquivSchemeHomOver (Over.mk f) f (n • (𝟙 (Over.mk f))) =
      L.nsmul f n RelativeGroupLaw.idPoint := by
  intro inst
  let _ : AddCommGroup (Over.mk f ⟶ Over.mk f) := inst
  let _ : GrpObj (Over.mk f) := L.grpObjOverMk
  induction n with
  | zero =>
    rw [zero_nsmul, L.nsmul_zero]
    exact L.overHomEquivSchemeHomOver_one (Over.mk f)
  | succ n ih =>
    rw [succ_nsmul, L.nsmul_succ]
    change overHomEquivSchemeHomOver (Over.mk f) f
      ((n • (𝟙 (Over.mk f))) * (𝟙 (Over.mk f))) = _
    rw [L.overHomEquivSchemeHomOver_mul, ih]
    rfl

theorem positiveCharacteristicSeed {k : Type u} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {A : Over (Spec (.of k))}
    [IsProper A.hom] [GeometricallyConnected A.hom] [GeometricallyReduced A.hom]
    [IsIntegral A.left] (G : PointLaw A) :
    ∃ (D : Movable A.left) (L : GermLine A.left), SymmetricPair G L D.val ∧
      (∀ x : A.left, ∃ b : Coeff A.left, IsSection L b ∧ IsUnit (b x)) := by
  let Ω := AlgebraicClosure k
  let b := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  have : IsIntegral ((Over.pullback b).obj A).left := group_family_integral G b
  have hf (x : A.left) : StalkFrobeniusFlat p x := stalkFrobeniusFlat_group Ω G x
  let _ : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have := QuasiCompact.compactSpace_of_compactSpace A.hom
  let _ : AlgebraicGeometry.IsNoetherian A.left := ⟨⟩
  have : A.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from A.hom]
    infer_instance
  let x : A.left := Classical.arbitrary _
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : A.left.Opens) from trivial)
  let _ : Nonempty U := ⟨⟨x, hx⟩⟩
  obtain ⟨D, hD⟩ := affine_boundary hf hU
  obtain ⟨L, a, ha, hstalk⟩ := exists_cartier_line D
  obtain ⟨E, M, hS⟩ := symmetrize G D (hD.symm ▸ hU) L ⟨a, ha, hstalk⟩
  have hmix (a b c : A ⟶ A) : Trivial (mixedLine G M a b c) :=
    cube_symmetric G M E hS a b c
  refine ⟨E * E, M * M, hS.square, ?_⟩
  exact free_square_of_mixed G E M hS (fun b z => hmix _ _ _)

theorem natCast_quadratic (D : ℤ → ℚ) (h0 : D 0 = 0)
    (hP : ∀ s : ℤ, D (s + 1) + D (s - 1) = D s + D s + (D 1 + D 1)) (n : ℕ) :
    D (n : ℤ) = (n : ℚ)^2 * D 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => simp
  | more n ih0 ih1 =>
    have h := hP ((n : ℤ) + 1)
    have h₁ : D ((n : ℤ) + 1) = ((n : ℚ) + 1)^2 * D 1 := by
      simpa only [Nat.cast_succ] using ih1
    have h₂ : ((n : ℤ) + 1) - 1 = n := by omega
    rw [h₂, ih0, h₁] at h
    have h₃ : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 1 + 1 := by omega
    rw [h₃]
    push_cast
    linear_combination h

theorem positive_dim_nsmul_ne_zero {k : Type u} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {A : Over (Spec (.of k))}
    [IsProper A.hom] [GeometricallyConnected A.hom] [GeometricallyReduced A.hom]
    [IsIntegral A.left] (G : PointLaw A) {d n : ℕ}
    (hdim : topologicalKrullDim A.left = d) (hd : 0 < d) (hn : n ≠ 0) :
    let _ := G.group A
    n • (𝟙 A) ≠ (0 : A ⟶ A) := by
  intro inst
  let _ : AddCommGroup (A ⟶ A) := inst
  obtain ⟨E, L, hL, hb⟩ := positiveCharacteristicSeed p G
  let f : ℤ →+ (A ⟶ A) :=
    { toFun := fun z => z • (𝟙 A)
      map_zero' := zero_zsmul _
      map_add' := fun a b => add_zsmul (𝟙 A) a b }
  have hf1 : f 1 = 𝟙 A := by change (1 : ℤ) • (𝟙 A) = 𝟙 A; exact one_zsmul _
  obtain ⟨m, hm, -, hrep, -⟩ := choose_represented_sections L E hL.1 hb (1 : ℤ) f hf1
  let i : Fin d := ⟨0, hd⟩
  let test : Fin d → Movable A.left := fun _ => m 1
  let D : ℤ → ℚ := fun s => intersectionClass G hdim.le (m s) i test
  have hD1 : D 1 ≠ 0 := by
    have hp := topProduct_pos G hdim.le test hdim.ge (fun j => by
      change IsAffineOpen (m 1).val.support.compl
      rw [hm]
      exact hL.2.1)
    have he : Function.update test i (m 1) = test := by
      exact Function.update_eq_self i test
    have hD : D 1 = (topProduct G hdim.le test : ℚ) := by
      change (topProduct G hdim.le (Function.update test i (m 1)) : ℚ) = _
      rw [he]
    rw [hD]
    exact Nat.cast_ne_zero.mpr hp.ne'
  have zero_val (s : ℤ) (hs : f s = 0) : D s = 0 := by
    have hr := hrep s
    rw [hs] at hr
    have hP : Nonempty (Pencil (m s).val (1 : Movable A.left).val) :=
      pencil_of_trivial (by rw [div_one]; exact pull_zero G L A) hr (represents_one _)
    exact congrFun (congrFun ((intersectionClass_pencil G hdim.le hP).trans
      (intersectionClass_one G hdim.le)) i) test
  have hquad (s : ℤ) : D (s + 1) + D (s - 1) = D s + D s + (D 1 + D 1) := by
    have hpull := represents_mul (hrep (s + 1)) (hrep (s - 1))
    rw [map_add, map_sub] at hpull
    have he : Nonempty (Pencil (m (s + 1) * m (s - 1) : Movable A.left).val
        (m s * m s * (m 1 * m 1) : Movable A.left).val) :=
      pencil_of_trivial
        (MerelFD.Cube.parallelogram G L hL.2.2.1 (f s) (f 1)
          (cube_symmetric G L E hL _ _ _))
        hpull (represents_mul (represents_mul (hrep s) (hrep s))
          (represents_mul (hrep 1) (hrep 1)))
    have hs := intersectionClass_pencil G hdim.le he
    simp only [intersectionClass_mul] at hs
    exact congrFun (congrFun hs i) test
  intro he
  have hfzero : f (n : ℤ) = 0 := by
    change (n : ℤ) • (𝟙 A) = 0
    rwa [natCast_zsmul]
  have h := (natCast_quadratic D (zero_val 0 (map_zero f)) hquad n).symm.trans
    (zero_val (n : ℤ) hfzero)
  exact (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn)) hD1) h

end
end DotTwoMerel.MultiplicationNonzeroDraft

end Src_DotTwoMultiplicationNonzeroDraft

section Src_DotTwoNYLL10

section ProofImplementation

namespace AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
namespace RelativeGroupLaw_formallyUnramified_schemeNsmul_of_forall_sqZero

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

private theorem
  formallyUnramified_schemeNsmul_of_forall_sqZero_s6aux
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      G.mul t x y = G.mul t y x)
    (n : ℕ)
    (hTF : ∀ (R' S' : CommRingCat.{u}) (φ : R' ⟶ S'), Function.Surjective φ →
      RingHom.ker φ.hom ^ 2 = ⊥ →
      ∀ (t : Spec R' ⟶ Spec (CommRingCat.of R)) (k : SchemeHomOver t f),
        schemeHomOverComp (Spec.map φ) rfl k = G.one (Spec.map φ ≫ t) →
        G.nsmul t n k = G.one t → k = G.one t) :
    FormallyUnramified (G.schemeNsmul n) := by
  have schemeHomOverComp_idPoint : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
      (x : SchemeHomOver t f), schemeHomOverComp x.1 x.2 (RelativeGroupLaw.idPoint (f := f)) = x :=
    fun x => Subtype.ext (Category.comp_id x.1)
  have nsmul_coe : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (m : ℕ) (x : SchemeHomOver
    t f),
      (G.nsmul t m x).1 = x.1 ≫ G.schemeNsmul m := by
    intro T t m x
    have h : schemeHomOverComp x.1 x.2 (G.nsmul f m RelativeGroupLaw.idPoint)
        = G.nsmul t m (schemeHomOverComp x.1 x.2 RelativeGroupLaw.idPoint) :=
      G.nsmul_natural f t x.1 x.2 m RelativeGroupLaw.idPoint
    rw [schemeHomOverComp_idPoint] at h
    exact (congrArg Subtype.val h).symm
  have pow_eq_nsmul : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (m : ℕ) (x :
    SchemeHomOver t f),
      (letI := G.pointGroup t; x ^ m) = G.nsmul t m x := by
    intro T t m x
    let := G.pointGroup t
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, ih, G.nsmul_succ]; rfl
  refine FormallyUnramified.of_hom_ext _ (fun R' S' φ hsurj hker g₁ g₂ hred hcomp => ?_)
  let t : Spec R' ⟶ Spec (CommRingCat.of R) := g₁ ≫ f
  have ht₂ : g₂ ≫ f = t := by
    have h₁ : g₁ ≫ f = g₁ ≫ G.schemeNsmul n ≫ f := by rw [G.schemeNsmul_over]
    have h₂ : g₂ ≫ f = g₂ ≫ G.schemeNsmul n ≫ f := by rw [G.schemeNsmul_over]
    rw [h₂, ← Category.assoc, ← hcomp, Category.assoc, ← h₁]
  let x₁ : SchemeHomOver t f := ⟨g₁, rfl⟩
  let x₂ : SchemeHomOver t f := ⟨g₂, ht₂⟩
  let : CommGroup (SchemeHomOver t f) :=
    { G.pointGroup t with mul_comm := hcomm t }
  have hnpow : x₁ ^ n = x₂ ^ n := by
    rw [pow_eq_nsmul, pow_eq_nsmul]
    exact Subtype.ext (((nsmul_coe n x₁).trans hcomp).trans (nsmul_coe n x₂).symm)
  let k : SchemeHomOver t f := x₁ * x₂⁻¹
  have hknpow : G.nsmul t n k = G.one t := by
    rw [← pow_eq_nsmul]
    change (x₁ * x₂⁻¹) ^ n = 1
    rw [← div_eq_mul_inv, div_pow, hnpow, div_self']
  let t' : Spec S' ⟶ Spec (CommRingCat.of R) := Spec.map φ ≫ t
  let grp' : Group (SchemeHomOver t' f) := G.pointGroup t'
  let red : SchemeHomOver t f →* SchemeHomOver t' f :=
    { toFun := schemeHomOverComp (Spec.map φ) rfl
      map_one' := G.one_natural t t' (Spec.map φ) rfl
      map_mul' := fun x y => G.mul_natural t t' (Spec.map φ) rfl x y }
  have hkred : schemeHomOverComp (Spec.map φ) rfl k = G.one (Spec.map φ ≫ t) := by
    have hx₁₂ : red x₁ = red x₂ := Subtype.ext hred
    change red (x₁ * x₂⁻¹) = 1
    rw [map_mul, map_inv, hx₁₂, mul_inv_cancel]
  have hkone : k = G.one t := hTF R' S' φ hsurj hker t k hkred hknpow
  have hx : x₁ = x₂ := by
    have : x₁ * x₂⁻¹ = 1 := hkone
    exact mul_inv_eq_one.mp this
  exact congrArg Subtype.val hx
end RelativeGroupLaw_formallyUnramified_schemeNsmul_of_forall_sqZero
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.AbelianSchemes AlgebraicCurves.Geometry.AbelianSchemes.Theorems AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs.RelativeGroupLaw_formallyUnramified_schemeNsmul_of_forall_sqZero
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
universe u
theorem
  GoodReductionJacobian.RelativeGroupLaw.formallyUnramified_schemeNsmul_of_forall_sqZero
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      G.mul t x y = G.mul t y x)
    (n : ℕ)
    (hTF : ∀ (R' S' : CommRingCat.{u}) (φ : R' ⟶ S'), Function.Surjective φ →
      RingHom.ker φ.hom ^ 2 = ⊥ →
      ∀ (t : Spec R' ⟶ Spec (CommRingCat.of R)) (k : SchemeHomOver t f),
        schemeHomOverComp (Spec.map φ) rfl k = G.one (Spec.map φ ≫ t) →
        G.nsmul t n k = G.one t → k = G.one t) :
    FormallyUnramified (G.schemeNsmul n) := by
  apply AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs.RelativeGroupLaw_formallyUnramified_schemeNsmul_of_forall_sqZero.formallyUnramified_schemeNsmul_of_forall_sqZero_s6aux (R := R) (A := A) (f := f) (G := G) (hcomm := hcomm) (n := n) (hTF := hTF) <;> assumption
end
end ProofImplementation

end Src_DotTwoNYLL10

section Src_DotTwoNeronFiniteEtaleTestDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra
open scoped nonZeroDivisors

namespace DotTwoMerel

universe u

theorem neron_genericAffinePoint_extends_of_smooth
    {R K W E : Type u} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing W] [Algebra R W] [Field E] [Algebra W E] [Algebra K E] [Algebra R E]
    [IsScalarTower R W E] [IsScalarTower R K E]
    [IsLocalization (Algebra.algebraMapSubmonoid W R⁰) E]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} (hN : NeronUniqueExtension R K f)
    (hW : Smooth (Spec.map (CommRingCat.ofHom (algebraMap R W))))
    (z : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R E))) f) :
    ∃ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R W))) f,
      Spec.map (CommRingCat.ofHom (algebraMap W E)) ≫ x.1 = z.1 := by
  let t := Spec.map (CommRingCat.ofHom (algebraMap R W))
  let i := specGenericFibreInclusion R K
  let s := Spec.map (CommRingCat.ofHom (algebraMap K E))
  let e : pullback t i ⟶ Spec (CommRingCat.of E) := AffineGenericLocalization.e R K W E
  let j : Spec (CommRingCat.of E) ⟶ pullback t i := AffineGenericLocalization.j R K W E
  have he : e ≫ s = pullback.snd t i := AffineGenericLocalization.e_snd R K W E
  have hji : j ≫ e = 𝟙 _ := AffineGenericLocalization.j_e R K W E
  have hj : j ≫ pullback.fst t i = Spec.map (CommRingCat.ofHom (algebraMap W E)) :=
    AffineGenericLocalization.j_fst R K W E
  have hbase : s ≫ i = Spec.map (CommRingCat.ofHom (algebraMap R E)) := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq R K E]
  have hz : (e ≫ z.1) ≫ f = pullback.snd t i ≫ i := by
    calc
      (e ≫ z.1) ≫ f = e ≫ (z.1 ≫ f) := Category.assoc _ _ _
      _ = e ≫ (s ≫ i) := congrArg (fun b => e ≫ b) (z.2.trans hbase.symm)
      _ = (e ≫ s) ≫ i := (Category.assoc _ _ _).symm
      _ = pullback.snd t i ≫ i := congrArg (fun b => b ≫ i) he
  let w : SchemeHomOver (pullback.snd t i) (pullback.snd f i) :=
    ⟨pullback.lift (e ≫ z.1) (pullback.snd t i) hz, pullback.lift_snd _ _ _⟩
  obtain ⟨x, hx⟩ := (hN _ t hW).2 w
  refine ⟨x, ?_⟩
  have hw : e ≫ z.1 = pullback.fst t i ≫ x.1 := by
    have hh := genericFibreRestrict_coe_comp_fst R K f t x
    rw [hx] at hh
    exact (pullback.lift_fst _ _ hz).symm.trans hh
  calc
    Spec.map (CommRingCat.ofHom (algebraMap W E)) ≫ x.1 =
        (j ≫ pullback.fst t i) ≫ x.1 := congrArg (fun b => b ≫ x.1) hj.symm
    _ = j ≫ (pullback.fst t i ≫ x.1) := Category.assoc _ _ _
    _ = j ≫ (e ≫ z.1) := congrArg (fun b => j ≫ b) hw.symm
    _ = (j ≫ e) ≫ z.1 := (Category.assoc _ _ _).symm
    _ = z.1 := (congrArg (fun b => b ≫ z.1) hji).trans (Category.id_comp _)

theorem finiteEtale_integralClosure_of_formallyUnramified
    {R K E : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field E] [Algebra K E] [Algebra R E] [IsScalarTower R K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    [Algebra.FormallyUnramified R (integralClosure R E)] :
    Module.Finite R (integralClosure R E) ∧ Algebra.Etale R (integralClosure R E) := by
  let W := integralClosure R E
  letI : Module.Finite R W := IsIntegralClosure.finite R K E W
  letI : Module.IsTorsionFree R E := Module.IsTorsionFree.trans_faithfulSMul R K E
  letI : Module.IsTorsionFree R W := IsIntegralClosure.isTorsionFree R E
  letI : Module.Flat R W := inferInstance
  letI : Algebra.FinitePresentation R W := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨inferInstance, Algebra.Etale.of_formallyUnramified_of_flat⟩

theorem neron_point_extends_over_unramified_integralClosure
    {R K E : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field E] [Algebra K E] [Algebra R E] [IsScalarTower R K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    [Algebra.FormallyUnramified R (integralClosure R E)]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} (hN : NeronUniqueExtension R K f)
    (z : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R E))) f) :
    ∃ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (integralClosure R E)))) f,
      Spec.map (CommRingCat.ofHom (algebraMap (integralClosure R E) E)) ≫ x.1 = z.1 := by
  let W := integralClosure R E
  letI : IsLocalization (Algebra.algebraMapSubmonoid W R⁰) E :=
    IsIntegralClosure.isLocalization R K E W
  letI : Algebra.Etale R W :=
    (finiteEtale_integralClosure_of_formallyUnramified (R := R) (K := K) (E := E)).2
  have hEt : Etale (Spec.map (CommRingCat.ofHom (algebraMap R W))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    change (algebraMap R W).Etale
    exact RingHom.etale_algebraMap.mpr inferInstance
  letI : Etale (Spec.map (CommRingCat.ofHom (algebraMap R W))) := hEt
  exact neron_genericAffinePoint_extends_of_smooth hN
    (inferInstanceAs (Smooth (Spec.map (CommRingCat.ofHom (algebraMap R W))))) z

end DotTwoMerel

end Src_DotTwoNeronFiniteEtaleTestDraft

section Src_DotTwoNeronPort004

section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace NeronModelInfra

section RestrictFunctoriality

variable (R K : Type u) [CommRing R] [Field K] [Algebra R K]
variable {X : Scheme.{u}}

theorem genericFibreRestrict_endComp (f : X ⟶ Spec (CommRingCat.of R))
    (φ ψ : SchemeHomOver f f) :
    genericFibreRestrict R K f f (schemeHomOverComp φ ψ) =
      schemeHomOverComp (genericFibreRestrict R K f f φ) (genericFibreRestrict R K f f ψ) :=
  genericFibreRestrict_schemeHomOverComp R K f f f φ ψ

end RestrictFunctoriality

section ExtensionEngines

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
variable {X Y : Scheme.{u}}

theorem neronHomRestrict_bijective_of_smooth {f : X ⟶ Spec (CommRingCat.of R)}
    (hf : NeronUniqueExtension R K f) {g : Y ⟶ Spec (CommRingCat.of R)} (hg : Smooth g) :
    Function.Bijective (genericFibreRestrict R K f g) :=
  hf Y g hg

theorem neronEndRestrict_bijective_of_smooth {f : X ⟶ Spec (CommRingCat.of R)}
    (hf : NeronUniqueExtension R K f) (hsm : Smooth f) :
    Function.Bijective (genericFibreRestrict R K f f) :=
  hf X f hsm

variable [IsDedekindDomain R] [IsFractionRing R K]
variable {f : X ⟶ Spec (CommRingCat.of R)}

theorem NeronModelPropertyBundle.homRestrict_bijective (h : NeronModelPropertyBundle R K f)
    {g : Y ⟶ Spec (CommRingCat.of R)} (hg : Smooth g) :
    Function.Bijective (genericFibreRestrict R K f g) :=
  h.neronMapping Y g hg

theorem NeronModelPropertyBundle.endRestrict_bijective (h : NeronModelPropertyBundle R K f) :
    Function.Bijective (genericFibreRestrict R K f f) :=
  h.neronMapping X f h.smooth

theorem NeronModelPropertyBundle.existsUnique_endExtension (h : NeronModelPropertyBundle R K f)
    (ψ : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))) :
    ∃! φ : SchemeHomOver f f, genericFibreRestrict R K f f φ = ψ :=
  h.endRestrict_bijective.existsUnique ψ

theorem NeronModelPropertyBundle.exists_endExtension_hom (h : NeronModelPropertyBundle R K f)
    (u : pullback f (specGenericFibreInclusion R K) ⟶
      pullback f (specGenericFibreInclusion R K))
    (hu : u ≫ pullback.snd f (specGenericFibreInclusion R K) =
      pullback.snd f (specGenericFibreInclusion R K)) :
    ∃ (v : X ⟶ X) (hv : v ≫ f = f), (genericFibreRestrict R K f f ⟨v, hv⟩).1 = u := by
  obtain ⟨⟨v, hv⟩, hφ⟩ := h.endRestrict_bijective.surjective ⟨u, hu⟩
  exact ⟨v, hv, congrArg Subtype.val hφ⟩

theorem NeronModelPropertyBundle.endExtension_unique_hom (h : NeronModelPropertyBundle R K f)
    {v₁ v₂ : X ⟶ X} (hv₁ : v₁ ≫ f = f) (hv₂ : v₂ ≫ f = f)
    (huv : (genericFibreRestrict R K f f ⟨v₁, hv₁⟩).1 =
      (genericFibreRestrict R K f f ⟨v₂, hv₂⟩).1) :
    v₁ = v₂ :=
  congrArg Subtype.val (h.endRestrict_bijective.injective (Subtype.ext huv))

theorem NeronModelPropertyBundle.integralPoints_bijective (h : NeronModelPropertyBundle R K f) :
    Function.Bijective
      (genericFibreRestrict R K f (𝟙 (Spec (CommRingCat.of R)))) :=
  h.neronMapping (Spec (CommRingCat.of R)) (𝟙 (Spec (CommRingCat.of R))) inferInstance

end ExtensionEngines

section ExtensionEquiv

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
variable [IsDedekindDomain R] [IsFractionRing R K]
variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}

noncomputable def NeronModelPropertyBundle.endExtensionEquiv
    (h : NeronModelPropertyBundle R K f) :
    SchemeHomOver f f ≃
      SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
        (pullback.snd f (specGenericFibreInclusion R K)) :=
  Equiv.ofBijective (genericFibreRestrict R K f f) h.endRestrict_bijective

@[simp]
theorem NeronModelPropertyBundle.endExtensionEquiv_apply (h : NeronModelPropertyBundle R K f)
    (φ : SchemeHomOver f f) :
    h.endExtensionEquiv φ = genericFibreRestrict R K f f φ :=
  rfl

@[simp]
theorem NeronModelPropertyBundle.endExtensionEquiv_symm_restrict
    (h : NeronModelPropertyBundle R K f) (φ : SchemeHomOver f f) :
    h.endExtensionEquiv.symm (genericFibreRestrict R K f f φ) = φ := by
  rw [← h.endExtensionEquiv_apply φ]
  exact h.endExtensionEquiv.symm_apply_apply φ

@[simp]
theorem NeronModelPropertyBundle.restrict_endExtensionEquiv_symm
    (h : NeronModelPropertyBundle R K f)
    (ψ : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))) :
    genericFibreRestrict R K f f (h.endExtensionEquiv.symm ψ) = ψ := by
  rw [← h.endExtensionEquiv_apply]
  exact h.endExtensionEquiv.apply_symm_apply ψ

theorem NeronModelPropertyBundle.endExtensionEquiv_symm_id
    (h : NeronModelPropertyBundle R K f) :
    h.endExtensionEquiv.symm
        (schemeHomOverId (pullback.snd f (specGenericFibreInclusion R K))) =
      schemeHomOverId f := by
  apply h.endRestrict_bijective.injective
  rw [h.restrict_endExtensionEquiv_symm]
  exact (genericFibreRestrict_schemeHomOverId R K f).symm

theorem NeronModelPropertyBundle.endExtensionEquiv_symm_comp
    (h : NeronModelPropertyBundle R K f)
    (ψ₁ ψ₂ : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))) :
    h.endExtensionEquiv.symm (schemeHomOverComp ψ₁ ψ₂) =
      schemeHomOverComp (h.endExtensionEquiv.symm ψ₁) (h.endExtensionEquiv.symm ψ₂) := by
  apply h.endRestrict_bijective.injective
  rw [h.restrict_endExtensionEquiv_symm, genericFibreRestrict_endComp,
    h.restrict_endExtensionEquiv_symm, h.restrict_endExtensionEquiv_symm]

theorem NeronModelPropertyBundle.endExtensionEquiv_symm_commute
    (h : NeronModelPropertyBundle R K f)
    {ψ₁ ψ₂ : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))}
    (hcomm : schemeHomOverComp ψ₁ ψ₂ = schemeHomOverComp ψ₂ ψ₁) :
    schemeHomOverComp (h.endExtensionEquiv.symm ψ₁) (h.endExtensionEquiv.symm ψ₂) =
      schemeHomOverComp (h.endExtensionEquiv.symm ψ₂) (h.endExtensionEquiv.symm ψ₁) := by
  rw [← h.endExtensionEquiv_symm_comp, ← h.endExtensionEquiv_symm_comp, hcomm]

theorem NeronModelPropertyBundle.endExtensionEquiv_symm_involution
    (h : NeronModelPropertyBundle R K f)
    {ψ : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))}
    (hinv : schemeHomOverComp ψ ψ =
      schemeHomOverId (pullback.snd f (specGenericFibreInclusion R K))) :
    schemeHomOverComp (h.endExtensionEquiv.symm ψ) (h.endExtensionEquiv.symm ψ) =
      schemeHomOverId f := by
  rw [← h.endExtensionEquiv_symm_comp, hinv, h.endExtensionEquiv_symm_id]

end ExtensionEquiv

section FamilyLayer

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
variable [IsDedekindDomain R] [IsFractionRing R K]
variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}

theorem NeronModelPropertyBundle.existsUnique_familyExtension
    (h : NeronModelPropertyBundle R K f) {J : Type*}
    (T : J → SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))) :
    ∃! S : J → SchemeHomOver f f, ∀ j, genericFibreRestrict R K f f (S j) = T j := by
  refine ⟨fun j => h.endExtensionEquiv.symm (T j),
    fun j => h.restrict_endExtensionEquiv_symm (T j), ?_⟩
  intro S' hS'
  funext j
  rw [← hS' j]
  exact (h.endExtensionEquiv_symm_restrict (S' j)).symm

theorem NeronModelPropertyBundle.familyExtension_relation
    (h : NeronModelPropertyBundle R K f) {J : Type*}
    (T : J → SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K)))
    {i j k : J} (hrel : schemeHomOverComp (T i) (T j) = T k) :
    schemeHomOverComp (h.endExtensionEquiv.symm (T i)) (h.endExtensionEquiv.symm (T j)) =
      h.endExtensionEquiv.symm (T k) := by
  rw [← hrel]
  exact (h.endExtensionEquiv_symm_comp (T i) (T j)).symm

end FamilyLayer

end NeronModelInfra

end
end

end Src_DotTwoNeronPort004

section Src_DotTwoNeronPort050

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace Smooth_isDiscreteValuationRing_stalk_of_forall_specializes
universe u
open CategoryTheory AlgebraicGeometry Topology

end Smooth_isDiscreteValuationRing_stalk_of_forall_specializes
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.Smooth_isDiscreteValuationRing_stalk_of_forall_specializes
universe u
open CategoryTheory AlgebraicGeometry Topology
theorem AlgebraicGeometry.Smooth.isDiscreteValuationRing_stalk_of_forall_specializes
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t]
    (η : T) (hηs : t.base η = IsLocalRing.closedPoint R)
    (hgen : ∀ y : T, y ⤳ η → t.base y = IsLocalRing.closedPoint R → y = η) :
    ∃ _ : IsDomain (T.presheaf.stalk η), IsDiscreteValuationRing (T.presheaf.stalk η) := by
  classical
  obtain ⟨hdom, hic⟩ :=
    AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing R t η
  refine ⟨hdom, ?_⟩
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let g : CommRingCat.of R ⟶ (Spec (CommRingCat.of R)).presheaf.stalk (t.base η) :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (Spec (CommRingCat.of R)).presheaf.germ ⊤ (t.base η)
      trivial
  let φ : CommRingCat.of R ⟶ T.presheaf.stalk η := g ≫ t.stalkMap η
  have hfac : T.fromSpecStalk η ≫ t = Spec.map φ := by
    rw [Spec.map_comp, ← Scheme.SpecMap_stalkMap_fromSpecStalk t, Spec.fromSpecStalk_eq]
  have hbase : ∀ 𝔮 : PrimeSpectrum (T.presheaf.stalk η),
      t.base ((T.fromSpecStalk η).base 𝔮) = (Spec.map φ).base 𝔮 := fun 𝔮 => by
    rw [← hfac]; rfl
  have hcomap : ∀ 𝔮 : PrimeSpectrum (T.presheaf.stalk η),
      ((Spec.map φ).base 𝔮).asIdeal = 𝔮.asIdeal.comap φ.hom := fun _ => rfl
  have key : ∀ 𝔮 : PrimeSpectrum (T.presheaf.stalk η), φ.hom ϖ ∈ 𝔮.asIdeal →
      𝔮 = IsLocalRing.closedPoint (T.presheaf.stalk η) := by
    intro 𝔮 hϖ𝔮
    have hy : t.base ((T.fromSpecStalk η).base 𝔮) = IsLocalRing.closedPoint R := by
      rw [hbase]
      apply PrimeSpectrum.ext
      change ((Spec.map φ).base 𝔮).asIdeal = IsLocalRing.maximalIdeal R
      rw [hcomap]
      have hne : 𝔮.asIdeal.comap φ.hom ≠ ⊥ := by
        intro h
        have hmem : ϖ ∈ 𝔮.asIdeal.comap φ.hom := hϖ𝔮
        rw [h] at hmem
        exact hϖ.ne_zero (Ideal.mem_bot.mp hmem)
      exact IsLocalRing.eq_maximalIdeal
        (Ring.DimensionLEOne.maximalOfPrime hne (Ideal.comap_isPrime φ.hom 𝔮.asIdeal))
    have hyη : (T.fromSpecStalk η).base 𝔮 ⤳ η := by
      have hmem : (T.fromSpecStalk η).base 𝔮 ∈ Set.range (T.fromSpecStalk η).base := ⟨𝔮, rfl⟩
      rwa [Scheme.range_fromSpecStalk] at hmem
    have heq := hgen _ hyη hy
    apply (T.fromSpecStalk η).isEmbedding.injective
    rw [heq, Scheme.fromSpecStalk_closedPoint]
  have hϖm : φ.hom ϖ ∈ IsLocalRing.maximalIdeal (T.presheaf.stalk η) := by
    have h1 : ((Spec.map φ).base (IsLocalRing.closedPoint _)).asIdeal = IsLocalRing.maximalIdeal R
      := by
      rw [← hbase, Scheme.fromSpecStalk_closedPoint, hηs]; rfl
    have h2 : ϖ ∈ (IsLocalRing.maximalIdeal (T.presheaf.stalk η)).comap φ.hom := by
      change ϖ ∈ (IsLocalRing.closedPoint (T.presheaf.stalk η)).asIdeal.comap φ.hom
      rw [← hcomap, h1]
      exact (IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit
    exact h2
  have hgreg : IsSMulRegular ((Spec (CommRingCat.of R)).presheaf.stalk (t.base η)) (g.hom ϖ) := by
    let : Algebra Γ(Spec (CommRingCat.of R), ⊤) ((Spec (CommRingCat.of R)).presheaf.stalk (t.base
      η)) :=
      ((Spec (CommRingCat.of R)).presheaf.germ ⊤ (t.base η) trivial).hom.toAlgebra
    have := (isAffineOpen_top (Spec (CommRingCat.of R))).isLocalization_stalk ⟨t.base η, trivial⟩
    have : IsDomain Γ(Spec (CommRingCat.of R), ⊤) :=
      Function.Injective.isDomain (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.injective
    have hle := ((isAffineOpen_top (Spec (CommRingCat.of R))).primeIdealOf
      ⟨t.base η, trivial⟩).asIdeal.primeCompl_le_nonZeroDivisors
    have : IsDomain ((Spec (CommRingCat.of R)).presheaf.stalk (t.base η)) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
    have hne : g.hom ϖ ≠ 0 := by
      intro h0
      have hinj := IsLocalization.injective ((Spec (CommRingCat.of R)).presheaf.stalk (t.base η))
        hle
      have h0' : algebraMap Γ(Spec (CommRingCat.of R), ⊤) ((Spec (CommRingCat.of R)).presheaf.stalk
        (t.base η))
            ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom ϖ)
          = algebraMap Γ(Spec (CommRingCat.of R), ⊤) ((Spec (CommRingCat.of R)).presheaf.stalk
            (t.base η)) 0 := by
        rw [map_zero]; exact h0
      have := hinj h0'
      exact hϖ.ne_zero ((Scheme.ΓSpecIso (CommRingCat.of
        R)).symm.commRingCatIsoToRingEquiv.injective
        (by rw [map_zero]; exact this))
    exact (IsRegular.of_ne_zero hne).left.isSMulRegular
  have hflat : (t.stalkMap η).hom.Flat := Flat.stalkMap t η
  have hreg : IsSMulRegular (T.presheaf.stalk η) (φ.hom ϖ) := by
    let := (t.stalkMap η).hom.toAlgebra
    have : Module.Flat ((Spec (CommRingCat.of R)).presheaf.stalk (t.base η)) (T.presheaf.stalk η)
      := hflat
    exact hgreg.of_flat
  have hne0 : φ.hom ϖ ≠ 0 := by
    intro h0
    have h1 : φ.hom ϖ * 1 = φ.hom ϖ * 0 := by rw [h0, zero_mul, zero_mul]
    exact one_ne_zero (hreg h1)
  have hht : (IsLocalRing.maximalIdeal (T.presheaf.stalk η)).height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {φ.hom ϖ}) _
      ⟨⟨inferInstance, (Ideal.span_singleton_le_iff_mem _).mpr hϖm⟩, fun q hq _ =>
        (congrArg PrimeSpectrum.asIdeal
          (key ⟨q, hq.1⟩ ((Ideal.span_singleton_le_iff_mem _).mp hq.2))).ge⟩
  have hdim : ringKrullDim (T.presheaf.stalk η) ≤ 1 := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact_mod_cast hht
  have : Ring.KrullDimLE 1 (T.presheaf.stalk η) := Ring.krullDimLE_iff.mpr hdim
  have hm0 : IsLocalRing.maximalIdeal (T.presheaf.stalk η) ≠ ⊥ := by
    intro h
    have hmem := hϖm
    rw [h] at hmem
    exact hne0 (Ideal.mem_bot.mp hmem)
  have hnf : ¬ IsField (T.presheaf.stalk η) := fun hf =>
    hm0 (IsLocalRing.isField_iff_maximalIdeal_eq.mp hf)
  have h03 : IsDiscreteValuationRing (T.presheaf.stalk η) ↔
      IsIntegrallyClosed (T.presheaf.stalk η) ∧
        ∃! P : Ideal (T.presheaf.stalk η), P ≠ ⊥ ∧ P.IsPrime :=
    (IsDiscreteValuationRing.TFAE (T.presheaf.stalk η) hnf).out 1 4
  refine h03.mpr ⟨hic, ?_⟩
  refine ⟨IsLocalRing.maximalIdeal _, ⟨hm0, inferInstance⟩, ?_⟩
  rintro P ⟨hP0, hPp⟩
  have hnotmin : P ∉ minimalPrimes (T.presheaf.stalk η) := by
    rw [IsDomain.minimalPrimes_eq_singleton_bot]; exact hP0
  exact IsLocalRing.eq_maximalIdeal
    (((Ring.krullDimLE_one_iff.mp inferInstance) P hPp).resolve_left hnotmin)
end
end ProofImplementation

end Src_DotTwoNeronPort050

section Src_DotTwoNeronPort060

universe u

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace SheafOfModules

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{u}) (h𝒪 : Presheaf.IsSheaf J (𝒪 ⋙ forget₂ CommRingCat RingCat))
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]

abbrev ringSheaf : Sheaf J RingCat.{u} := ⟨𝒪 ⋙ forget₂ CommRingCat RingCat, h𝒪⟩

abbrev PMod := PresheafOfModules.{u} (𝒪 ⋙ forget₂ CommRingCat RingCat)

abbrev presheafW (J : GrothendieckTopology C) (𝒪 : Cᵒᵖ ⥤ CommRingCat.{u}) :
    MorphismProperty (PMod 𝒪) :=
  (J.W (A := AddCommGrpCat.{u})).inverseImage
    (PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat))

abbrev sheafifyFunctor : PMod 𝒪 ⥤ SheafOfModules.{u} (ringSheaf 𝒪 h𝒪) :=
  PresheafOfModules.sheafification (R := ringSheaf 𝒪 h𝒪) (𝟙 (𝒪 ⋙ forget₂ CommRingCat RingCat))

abbrev toPMod : SheafOfModules.{u} (ringSheaf 𝒪 h𝒪) ⥤ PMod 𝒪 :=
  SheafOfModules.forget (ringSheaf 𝒪 h𝒪) ⋙
    PresheafOfModules.restrictScalars (𝟙 (𝒪 ⋙ forget₂ CommRingCat RingCat))

abbrev sheafifyAdj : sheafifyFunctor 𝒪 h𝒪 ⊣ toPMod 𝒪 h𝒪 :=
  PresheafOfModules.sheafificationAdjunction (R := ringSheaf 𝒪 h𝒪)
    (𝟙 (𝒪 ⋙ forget₂ CommRingCat RingCat))

instance : (toPMod 𝒪 h𝒪).Faithful := (sheafifyAdj 𝒪 h𝒪).fullyFaithfulROfIsIsoCounit.faithful
instance : (toPMod 𝒪 h𝒪).Full := (sheafifyAdj 𝒪 h𝒪).fullyFaithfulROfIsIsoCounit.full

instance : (sheafifyFunctor 𝒪 h𝒪).IsLocalization (presheafW J 𝒪) := inferInstance

include h𝒪 in
theorem presheafW_isMonoidal : (presheafW J 𝒪).IsMonoidal := by
  let α : 𝒪 ⋙ forget₂ CommRingCat RingCat ⟶ 𝒪 ⋙ forget₂ CommRingCat RingCat :=
    NatTrans.id (𝒪 ⋙ forget₂ CommRingCat RingCat)
  have : Presheaf.IsLocallyInjective J α :=
    Presheaf.isLocallyInjective_of_injective J α (fun _ => Function.injective_id)
  have : Presheaf.IsLocallySurjective J α :=
    Presheaf.isLocallySurjective_of_surjective J α (fun _ => Function.surjective_id)
  exact PresheafOfModules.isMonoidal_inverseImage_W_toPresheaf 𝒪 (ringSheaf 𝒪 h𝒪) α

def sheafifyCounitIso (M : SheafOfModules.{u} (ringSheaf 𝒪 h𝒪)) :
    (sheafifyFunctor 𝒪 h𝒪).obj ((toPMod 𝒪 h𝒪).obj M) ≅ M :=
  (asIso (sheafifyAdj 𝒪 h𝒪).counit).app M

variable [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]

def sheafifyUnitIso : (sheafifyFunctor 𝒪 h𝒪).obj (𝟙_ (PMod 𝒪)) ≅
    (unit (ringSheaf 𝒪 h𝒪) : SheafOfModules.{u} (ringSheaf 𝒪 h𝒪)) :=
  sheafifyCounitIso 𝒪 h𝒪 (unit (ringSheaf 𝒪 h𝒪))

instance monoidalCategory : MonoidalCategory (SheafOfModules.{u} (ringSheaf 𝒪 h𝒪)) :=
  letI := presheafW_isMonoidal 𝒪 h𝒪
  inferInstanceAs (MonoidalCategory
    (LocalizedMonoidal (L := sheafifyFunctor 𝒪 h𝒪) (W := presheafW J 𝒪) (sheafifyUnitIso 𝒪 h𝒪)))

instance symmetricCategory : SymmetricCategory (SheafOfModules.{u} (ringSheaf 𝒪 h𝒪)) :=
  letI := presheafW_isMonoidal 𝒪 h𝒪
  inferInstanceAs (SymmetricCategory
    (LocalizedMonoidal (L := sheafifyFunctor 𝒪 h𝒪) (W := presheafW J 𝒪) (sheafifyUnitIso 𝒪 h𝒪)))

instance sheafifyFunctor_monoidal : (sheafifyFunctor 𝒪 h𝒪).Monoidal :=
  letI := presheafW_isMonoidal 𝒪 h𝒪
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory
    (L := sheafifyFunctor 𝒪 h𝒪) (W := presheafW J 𝒪) (sheafifyUnitIso 𝒪 h𝒪)).Monoidal

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
@[simp] theorem tensorUnit_eq : 𝟙_ (SheafOfModules.{u} (ringSheaf 𝒪 h𝒪)) = unit _ := rfl

instance monoidalClosed : MonoidalClosed (SheafOfModules.{u} (ringSheaf 𝒪 h𝒪)) :=
  Monoidal.Reflective.monoidalClosed (sheafifyAdj 𝒪 h𝒪)

def tensorIsoSheafify (L M : SheafOfModules.{u} (ringSheaf 𝒪 h𝒪)) :
    (sheafifyFunctor 𝒪 h𝒪).obj (L.val ⊗ M.val) ≅ L ⊗ M :=
  (Functor.Monoidal.μIso (sheafifyFunctor 𝒪 h𝒪) L.val M.val).symm ≪≫
    (sheafifyCounitIso 𝒪 h𝒪 L ⊗ᵢ sheafifyCounitIso 𝒪 h𝒪 M)

end SheafOfModules

private abbrev presheafOfModulesCatS6 (X : AlgebraicGeometry.Scheme.{u}) :=
  PresheafOfModules.{u} (X.sheaf.obj ⋙ forget₂ CommRingCat RingCat)

namespace AlgebraicGeometry

variable (X : Scheme.{u})

instance Scheme.PresheafOfModules.monoidalCategory : MonoidalCategory X.PresheafOfModules :=
  inferInstanceAs (MonoidalCategory (presheafOfModulesCatS6 X))
instance Scheme.PresheafOfModules.symmetricCategory : SymmetricCategory X.PresheafOfModules :=
  inferInstanceAs (SymmetricCategory (presheafOfModulesCatS6 X))
instance Scheme.PresheafOfModules.monoidalClosed : MonoidalClosed X.PresheafOfModules :=
  inferInstanceAs (MonoidalClosed (presheafOfModulesCatS6 X))

instance Scheme.Modules.monoidalCategory : MonoidalCategory X.Modules :=
  SheafOfModules.monoidalCategory (J := Opens.grothendieckTopology X)
    X.sheaf.obj X.ringCatSheaf.property
instance Scheme.Modules.symmetricCategory : SymmetricCategory X.Modules :=
  SheafOfModules.symmetricCategory (J := Opens.grothendieckTopology X)
    X.sheaf.obj X.ringCatSheaf.property
instance Scheme.Modules.monoidalClosed : MonoidalClosed X.Modules :=
  SheafOfModules.monoidalClosed (J := Opens.grothendieckTopology X)
    X.sheaf.obj X.ringCatSheaf.property

variable {X}

abbrev Scheme.Modules.tensor (L M : X.Modules) : X.Modules := L ⊗ M

abbrev Scheme.Modules.dual (L : X.Modules) : X.Modules := (ihom L).obj (𝟙_ X.Modules)

@[simp] theorem Scheme.Modules.tensorUnit_eq :
    𝟙_ X.Modules = SheafOfModules.unit X.ringCatSheaf := rfl

theorem Scheme.Modules.exists_hom_ne_zero (M : X.Modules) (σ : Γ(M, ⊤)) (hσ : σ ≠ 0) :
    ∃ s : 𝟙_ X.Modules ⟶ M, s ≠ 0 := by
  let s : 𝟙_ X.Modules ⟶ M := (SheafOfModules.unitHomEquiv M).symm (M.topSection σ)
  refine ⟨s, fun h0 => hσ ?_⟩
  have hs : (SheafOfModules.unitHomEquiv M) s = M.topSection σ :=
    Equiv.apply_symm_apply _ _
  have htop : (M.topSection σ).val (Opposite.op ⊤) = σ :=
    M.topSection_top σ
  have happ : (M.topSection σ).val (Opposite.op ⊤) =
      (Scheme.Modules.Hom.app s ⊤) (1 : Γ(X, ⊤)) := by
    rw [← hs]
    rfl
  rw [← htop, happ, h0, Scheme.Modules.Hom.zero_app]
  rfl

variable (X) in

abbrev Scheme.Modules.sheafify : X.PresheafOfModules ⥤ X.Modules :=
  SheafOfModules.sheafifyFunctor X.sheaf.obj X.ringCatSheaf.property

instance : (Scheme.Modules.sheafify X).Monoidal :=
  SheafOfModules.sheafifyFunctor_monoidal (J := Opens.grothendieckTopology X)
    X.sheaf.obj X.ringCatSheaf.property

def Scheme.Modules.tensorIsoSheafify (L M : X.Modules) :
    (Scheme.Modules.sheafify X).obj (L.val ⊗ M.val) ≅ L ⊗ M :=
  SheafOfModules.tensorIsoSheafify X.sheaf.obj X.ringCatSheaf.property L M

end AlgebraicGeometry

end

end Src_DotTwoNeronPort060

section Src_DotTwoNeronPort203

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace exists_isProper_surjective_isOpenImmersion_comp_eq_of_isSeparated

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology

universe u

namespace SolCH

section Coprod

scoped instance isProper_coprodMap {X Y X' Y' : Scheme.{u}} (a : X ⟶ X') (b : Y ⟶ Y')
    [IsProper a] [IsProper b] : IsProper (coprod.map a b) :=
  IsZariskiLocalAtTarget.coprodMap (P := @IsProper) a b ‹_› ‹_›

scoped instance isProper_coprodDesc {U V X : Scheme.{u}} (a : U ⟶ X) (b : V ⟶ X)
    [IsProper a] [IsProper b] : IsProper (coprod.desc a b) := by
  have : coprod.desc a b = coprod.map a b ≫ coprod.desc (𝟙 X) (𝟙 X) := by
    rw [coprod.map_desc, Category.comp_id, Category.comp_id]
  rw [this]
  infer_instance

lemma range_coprodDesc {U V X : Scheme.{u}} (a : U ⟶ X) (b : V ⟶ X) :
    Set.range (coprod.desc a b) = Set.range a ∪ Set.range b := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨(w | w), rfl⟩ := (coprodMk U V).surjective w
    · left
      refine ⟨w, ?_⟩
      rw [coprodMk_inl, ← Scheme.Hom.comp_apply, coprod.inl_desc]
    · right
      refine ⟨w, ?_⟩
      rw [coprodMk_inr, ← Scheme.Hom.comp_apply, coprod.inr_desc]
  · rintro (⟨w, rfl⟩ | ⟨w, rfl⟩)
    · exact ⟨(coprod.inl : U ⟶ U ⨿ V) w, by rw [← Scheme.Hom.comp_apply, coprod.inl_desc]⟩
    · exact ⟨(coprod.inr : V ⟶ U ⨿ V) w, by rw [← Scheme.Hom.comp_apply, coprod.inr_desc]⟩

end Coprod

section Envelope

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

def HasEnvelope (S : Set X) : Prop :=
  ∃ (X' P : Scheme.{u}) (π : X' ⟶ X) (j : X' ⟶ P) (q : P ⟶ Spec (CommRingCat.of A)),
    IsProper π ∧ Set.range π = S ∧ IsOpenImmersion j ∧ IsProper q ∧ j ≫ q = π ≫ f

lemma HasEnvelope.empty : HasEnvelope f ∅ := by
  refine ⟨∅, ∅, Scheme.emptyTo X, 𝟙 _, Scheme.emptyTo _, ?_, ?_, inferInstance, ?_,
    Subsingleton.elim _ _⟩
  · have : IsClosedImmersion (Scheme.emptyTo X) :=
      IsClosedImmersion.of_isPreimmersion _ (by rw [Set.range_eq_empty]; exact isClosed_empty)
    infer_instance
  · exact Set.range_eq_empty _
  · have : IsClosedImmersion (Scheme.emptyTo (Spec (CommRingCat.of A))) :=
      IsClosedImmersion.of_isPreimmersion _ (by rw [Set.range_eq_empty]; exact isClosed_empty)
    infer_instance

variable {f}

lemma HasEnvelope.union {S T : Set X} (hS : HasEnvelope f S) (hT : HasEnvelope f T) :
    HasEnvelope f (S ∪ T) := by
  obtain ⟨X₁, P₁, π₁, j₁, q₁, hπ₁, hr₁, hj₁, hq₁, h₁⟩ := hS
  obtain ⟨X₂, P₂, π₂, j₂, q₂, hπ₂, hr₂, hj₂, hq₂, h₂⟩ := hT
  refine ⟨X₁ ⨿ X₂, P₁ ⨿ P₂, coprod.desc π₁ π₂, coprod.map j₁ j₂, coprod.desc q₁ q₂,
    inferInstance, ?_, inferInstance, inferInstance, ?_⟩
  · rw [range_coprodDesc, hr₁, hr₂]
  · ext
    · simp [h₁, h₂]
    · simp [h₁, h₂]

variable (f)

lemma HasEnvelope.of_isIntegral [IsNoetherianRing A] [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] {Z : Scheme.{u}} [IsIntegral Z] (i : Z ⟶ X) [IsClosedImmersion i] :
    HasEnvelope f (Set.range i) := by
  obtain ⟨X', P, π', j, q, hπ', hsurj, hj, hq, hcomm⟩ :=
    AlgebraicGeometry.exists_isProper_surjective_isOpenImmersion_comp_eq_of_isIntegral (i ≫ f)
  refine ⟨X', P, π' ≫ i, j, q, inferInstance, ?_, hj, hq, by rw [hcomm, Category.assoc]⟩
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hsurj.surj.range_eq, Set.image_univ]

end Envelope

section Reduced

variable {X : Scheme.{u}}

lemma isReduced_subscheme_vanishingIdeal (Z : Closeds X) :
    IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  exact
    (AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal_and_le_ker
    Z).1

lemma isIntegral_subscheme_vanishingIdeal (Z : Closeds X) (hZ : IsIrreducible (Z : Set X)) :
    IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  have := isReduced_subscheme_vanishingIdeal Z
  have : IrreducibleSpace (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
    have h : IsIrreducible ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set X) := by
      rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact Subtype.irreducibleSpace h
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end Reduced

section Main

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
  [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]

lemma hasEnvelope_of_mem_irreducibleComponents (Z : Set X) (hZ : Z ∈ irreducibleComponents X) :
    HasEnvelope f Z := by
  let Zc : Closeds X := ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩
  have := isIntegral_subscheme_vanishingIdeal Zc hZ.1
  have := HasEnvelope.of_isIntegral f (Scheme.IdealSheafData.vanishingIdeal Zc).subschemeι
  rwa [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    at this

lemma hasEnvelope_biUnion (s : Finset (Set X)) (hs : ↑s ⊆ irreducibleComponents X) :
    HasEnvelope f (⋃ Z ∈ s, Z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasEnvelope.empty f
  | insert Z s hZs ih =>
    rw [Finset.set_biUnion_insert]
    rw [Finset.coe_insert] at hs
    exact (hasEnvelope_of_mem_irreducibleComponents f Z (hs (Set.mem_insert _ _))).union
      (ih ((Set.subset_insert _ _).trans hs))

theorem main :
    ∃ (X' P : Scheme.{u}) (π : X' ⟶ X) (j : X' ⟶ P) (q : P ⟶ Spec (CommRingCat.of A)),
      IsProper π ∧ Surjective π ∧ IsOpenImmersion j ∧ IsProper q ∧ j ≫ q = π ≫ f := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have hfin : (irreducibleComponents X).Finite := NoetherianSpace.finite_irreducibleComponents
  obtain ⟨X', P, π, j, q, hπ, hr, hj, hq, hc⟩ :=
    hasEnvelope_biUnion f hfin.toFinset (fun _ hZ => hfin.mem_toFinset.mp hZ)
  refine ⟨X', P, π, j, q, hπ, ⟨?_⟩, hj, hq, hc⟩
  rw [← Set.range_eq_univ, hr, Set.eq_univ_iff_forall]
  intro x
  simp only [Set.Finite.mem_toFinset, Set.mem_iUnion, exists_prop]
  exact ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x,
    mem_irreducibleComponent⟩

end Main

end SolCH



end exists_isProper_surjective_isOpenImmersion_comp_eq_of_isSeparated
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
open AlgebraicCurves.Geometry.Schemes.Proofs.exists_isProper_surjective_isOpenImmersion_comp_eq_of_isSeparated
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology

universe u

theorem AlgebraicGeometry.exists_isProper_surjective_isOpenImmersion_comp_eq_of_isSeparated
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (X' P : Scheme.{u}) (π : X' ⟶ X) (j : X' ⟶ P) (q : P ⟶ Spec (CommRingCat.of A)),
      IsProper π ∧ Surjective π ∧ IsOpenImmersion j ∧ IsProper q ∧ j ≫ q = π ≫ f :=
  SolCH.main f
end

end Src_DotTwoNeronPort203

section Src_DotTwoNeronPort208

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

open AlgebraicGeometry.Scheme.Hom (le_preimage_top)

namespace AlgebraicGeometry.ClosedBaseChangeLifts

variable {X : Scheme.{u}} {A : CommRingCat.{u}} (p : X ⟶ Spec A)

abbrev quot (I : Ideal A) : A ⟶ CommRingCat.of (A ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)

abbrev XI (I : Ideal A) : Scheme.{u} := pullback p (Spec.map (quot I))

abbrev ι (I : Ideal A) : XI p I ⟶ X := pullback.fst _ _

abbrev pI (I : Ideal A) : XI p I ⟶ Spec (.of (A ⧸ I)) := pullback.snd _ _

noncomputable def alg (U : X.Opens) : A →+* Γ(X, U) :=
  (p.appLE ⊤ U (le_preimage_top p U)).hom.comp (Scheme.ΓSpecIso A).inv.hom

noncomputable def φ (I : Ideal A) : A ⧸ I →+* Γ(XI p I, ⊤) :=
  ((pI p I).appTop).hom.comp (Scheme.ΓSpecIso (.of (A ⧸ I))).inv.hom

lemma alg_map {U V : X.Opens} (i : V ≤ U) (a : A) :
    X.presheaf.map (homOfLE i).op (alg p U a) = alg p V a := by
  simp only [alg, RingHom.coe_comp, Function.comp_apply]
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

lemma ker_ι_app (I : Ideal A) {U : X.Opens} (hU : IsAffineOpen U) :
    RingHom.ker ((ι p I).app U).hom = I.map (alg p U) ∧ Function.Surjective ((ι p I).app U) := by
  let h : IsPullback (ι p I) (pI p I) p (Spec.map (quot I)) := IsPullback.of_hasPullback _ _
  have hφ : Function.Surjective (quot I).hom := Ideal.Quotient.mk_surjective
  have hker := Scheme.Hom.ker_app_of_closed_baseChange p (pI p I) (ι p I) (quot I) h hφ U hU
  have hquot : RingHom.ker (quot I).hom = I := Ideal.mk_ker
  rw [hquot] at hker
  exact ⟨hker, Scheme.Hom.surjective_app_of_closed_baseChange p (pI p I) (ι p I) (quot I) h hφ U hU⟩

def LiftsAt (I : Ideal A) (U : X.Opens) (t : Γ(XI p I, ⊤)) (c : Γ(X, U)) : Prop :=
  (ι p I).app U c = (XI p I).presheaf.map (homOfLE le_top).op t

lemma LiftsAt.exists (I : Ideal A) {U : X.Opens} (hU : IsAffineOpen U) (t : Γ(XI p I, ⊤)) :
    ∃ c, LiftsAt p I U t c :=
  (ker_ι_app p I hU).2 _

lemma LiftsAt.zero (I : Ideal A) (U : X.Opens) : LiftsAt p I U 0 0 := by
  simp only [LiftsAt, map_zero]

lemma LiftsAt.add {I : Ideal A} {U : X.Opens} {t t' : Γ(XI p I, ⊤)} {c c' : Γ(X, U)}
    (h : LiftsAt p I U t c) (h' : LiftsAt p I U t' c') : LiftsAt p I U (t + t') (c + c') := by
  simp only [LiftsAt, map_add] at *; rw [h, h']

lemma LiftsAt.sub {I : Ideal A} {U : X.Opens} {t t' : Γ(XI p I, ⊤)} {c c' : Γ(X, U)}
    (h : LiftsAt p I U t c) (h' : LiftsAt p I U t' c') : LiftsAt p I U (t - t') (c - c') := by
  simp only [LiftsAt, map_sub] at *; rw [h, h']

lemma LiftsAt.mul {I : Ideal A} {U : X.Opens} {t t' : Γ(XI p I, ⊤)} {c c' : Γ(X, U)}
    (h : LiftsAt p I U t c) (h' : LiftsAt p I U t' c') : LiftsAt p I U (t * t') (c * c') := by
  simp only [LiftsAt, map_mul] at *; rw [h, h']

lemma LiftsAt.sub_mem_iff {I : Ideal A} {U : X.Opens} (hU : IsAffineOpen U) {t : Γ(XI p I, ⊤)}
    {c c' : Γ(X, U)} (h : LiftsAt p I U t c) :
    LiftsAt p I U t c' ↔ c - c' ∈ I.map (alg p U) := by
  rw [← (ker_ι_app p I hU).1, RingHom.mem_ker, map_sub, sub_eq_zero]
  unfold LiftsAt at *
  rw [h]
  exact eq_comm

lemma LiftsAt.mem_iff_of_zero {I : Ideal A} {U : X.Opens} (hU : IsAffineOpen U) {c : Γ(X, U)} :
    LiftsAt p I U 0 c ↔ c ∈ I.map (alg p U) := by
  have := (LiftsAt.zero p I U).sub_mem_iff p hU (c' := c)
  rw [zero_sub, neg_mem_iff] at this
  exact this

lemma LiftsAt.restrict {I : Ideal A} {U V : X.Opens} (i : V ≤ U) {t : Γ(XI p I, ⊤)} {c : Γ(X, U)}
    (h : LiftsAt p I U t c) : LiftsAt p I V t (X.presheaf.map (homOfLE i).op c) := by
  unfold LiftsAt at *
  have := (ι p I).naturality (homOfLE i).op
  have h2 := congrArg (fun φ => φ.hom c) this
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  change (ι p I).app V (X.presheaf.map (homOfLE i).op c) = _
  rw [← CommRingCat.comp_apply, this, CommRingCat.comp_apply, h, ← CommRingCat.comp_apply,
    ← Functor.map_comp]
  rfl

lemma LiftsAt.alg (I : Ideal A) (U : X.Opens) (a : A) :
    LiftsAt p I U (φ p I (Ideal.Quotient.mk I a)) (alg p U a) := by
  let V := (ι p I) ⁻¹ᵁ U
  let coeff := ((pI p I).constToPresheaf.app (op V)).hom
  change (ι p I).app U (ClosedBaseChangeLifts.alg p U a) =
    (XI p I).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (φ p I (Ideal.Quotient.mk I a))
  calc
    _ = ((((ι p I) ≫ p).constToPresheaf.app (op V)).hom) a :=
      DFunLike.congr_fun (Scheme.Hom.constToPresheaf_comp_app (ι p I) p U) a
    _ = coeff (Ideal.Quotient.mk I a) := by
      rw [pullback.condition, Scheme.Hom.constToPresheaf_comp_Spec_map]
      rfl
    _ = (XI p I).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
        (ClosedBaseChangeLifts.alg (pI p I) ⊤ (Ideal.Quotient.mk I a)) :=
      (alg_map (pI p I) (le_top : V ≤ ⊤) (Ideal.Quotient.mk I a)).symm
    _ = _ := by
      have h := (pI p I).appLE_top_eq_appTop
      unfold ClosedBaseChangeLifts.alg φ
      rw [h]

lemma eq_zero_of_forall_affine (I : Ideal A) (t : Γ(XI p I, ⊤))
    (h : ∀ U : X.affineOpens,
      (XI p I).presheaf.map (homOfLE (le_top (a := (ι p I) ⁻¹ᵁ U))).op t = 0) :
    t = 0 := by
  have hcov : (⊤ : (XI p I).Opens) ≤ ⨆ U : X.affineOpens, (ι p I) ⁻¹ᵁ (U : X.Opens) := by
    rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top]
    exact le_top
  refine TopCat.Sheaf.eq_of_locally_eq' (XI p I).sheaf
    (fun U : X.affineOpens => (ι p I) ⁻¹ᵁ (U : X.Opens))
    ⊤ (fun U => homOfLE le_top) hcov t 0 ?_
  intro U
  rw [map_zero]
  exact h U

lemma eq_zero_of_forall_liftsAt (I : Ideal A) (t : Γ(XI p I, ⊤))
    (h : ∀ U : X.affineOpens, ∀ c, LiftsAt p I U t c → c ∈ I.map (alg p U)) : t = 0 := by
  apply eq_zero_of_forall_affine
  intro U
  obtain ⟨c, hc⟩ := LiftsAt.exists p I U.2 t
  have := h U c hc
  rw [← (ker_ι_app p I U.2).1, RingHom.mem_ker] at this
  unfold LiftsAt at hc
  rw [← hc]
  exact this

lemma eq_of_forall_liftsAt (I : Ideal A) (t t' : Γ(XI p I, ⊤))
    (h : ∀ U : X.affineOpens, ∃ c, LiftsAt p I U t c ∧ LiftsAt p I U t' c) : t = t' := by
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_liftsAt
  intro U c hc
  obtain ⟨d, hd, hd'⟩ := h U
  have h0 : LiftsAt p I U (t - t') 0 := by simpa only [sub_self] using hd.sub p hd'
  have := (h0.sub_mem_iff p U.2).mp hc
  simpa only [zero_sub, neg_mem_iff] using this

lemma presheaf_map_congr {Y : Scheme.{u}} {U V : Y.Opens} (i j : op U ⟶ op V) (s : Γ(Y, U)) :
    Y.presheaf.map i s = Y.presheaf.map j s := by
  rw [Subsingleton.elim i j]

lemma LiftsAt.of_appTop (I : Ideal A) (U : X.Opens) (a : Γ(X, ⊤)) :
    LiftsAt p I U ((ι p I).appTop a) (X.presheaf.map (homOfLE (le_top (a := U))).op a) := by
  unfold LiftsAt
  have nat := (ι p I).naturality (homOfLE (le_top (a := U))).op
  have h2 := congrArg (fun φ => φ.hom a) nat
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  change ((ι p I).app U) ((X.presheaf.map (homOfLE le_top).op) a) = _
  erw [h2]
  exact presheaf_map_congr _ _ _

lemma LiftsAt.trans_of {I J : Ideal A} (τ : XI p J ⟶ XI p I) (hτ : τ ≫ ι p I = ι p J)
    {U : X.Opens} {t : Γ(XI p I, ⊤)} {c : Γ(X, U)}
    (h : LiftsAt p I U t c) : LiftsAt p J U (τ.appTop t) c := by
  unfold LiftsAt at h ⊢
  have hpre : (ι p J) ⁻¹ᵁ U = τ ⁻¹ᵁ ((ι p I) ⁻¹ᵁ U) := by
    rw [← hτ, Scheme.Hom.comp_preimage]
  let τU : Γ(XI p I, (ι p I) ⁻¹ᵁ U) ⟶ Γ(XI p J, (ι p J) ⁻¹ᵁ U) :=
    τ.appLE ((ι p I) ⁻¹ᵁ U) ((ι p J) ⁻¹ᵁ U) hpre.le
  have hcomp : (ι p I).app U ≫ τU = (ι p J).app U := by
    change (ι p I).app U ≫
      τ.appLE ((ι p I) ⁻¹ᵁ U) ((ι p J) ⁻¹ᵁ U) hpre.le = (ι p J).app U
    rw [← (ι p I).appLE_eq_app]
    exact (Scheme.Hom.appLE_comp_appLE τ (ι p I) U
      ((ι p I) ⁻¹ᵁ U) ((ι p J) ⁻¹ᵁ U) le_rfl hpre.le).trans
      ((Scheme.Hom.appLE_congr_hom hτ U ((ι p J) ⁻¹ᵁ U) _ le_rfl).trans
        (ι p J).appLE_eq_app)
  have hmap : (XI p I).presheaf.map (homOfLE le_top).op ≫ τU =
      τ.appTop ≫ (XI p J).presheaf.map (homOfLE le_top).op :=
    τ.map_appLE hpre.le (homOfLE (le_top (a := (ι p I) ⁻¹ᵁ U))).op
  calc
    (ι p J).app U c = τU ((ι p I).app U c) :=
      (congrArg (fun ψ : Γ(X, U) ⟶ Γ(XI p J, (ι p J) ⁻¹ᵁ U) => ψ c) hcomp).symm
    _ = τU ((XI p I).presheaf.map (homOfLE le_top).op t) := congrArg τU h
    _ = (XI p J).presheaf.map (homOfLE le_top).op (τ.appTop t) :=
      congrArg (fun ψ : Γ(XI p I, ⊤) ⟶ Γ(XI p J, (ι p J) ⁻¹ᵁ U) => ψ t) hmap

lemma eq_of_forall_liftsAt_cover (I : Ideal A) {κ : Type*} (W : κ → X.Opens)
    (hcov : ⨆ k, W k = ⊤) (t t' : Γ(XI p I, ⊤))
    (h : ∀ k, ∃ c, LiftsAt p I (W k) t c ∧ LiftsAt p I (W k) t' c) : t = t' := by
  have hcov' : (⊤ : (XI p I).Opens) ≤ ⨆ k, (ι p I) ⁻¹ᵁ (W k) := by
    rw [← Scheme.Hom.preimage_iSup, hcov]
    exact le_top
  refine TopCat.Sheaf.eq_of_locally_eq' (XI p I).sheaf (fun k => (ι p I) ⁻¹ᵁ (W k))
    ⊤ (fun k => homOfLE le_top) hcov' t t' ?_
  intro k
  obtain ⟨c, hc, hc'⟩ := h k
  unfold LiftsAt at hc hc'
  exact hc.symm.trans hc'

end AlgebraicGeometry.ClosedBaseChangeLifts

end

end Src_DotTwoNeronPort208

section Src_DotTwoOfficialEndDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DotTwoMerel
noncomputable section

def restrictNaturalAdditiveFamily {S : Scheme.{0}} {Q B X : Over S}
    (J : ∀ T : Over S, AddCommGroup (T ⟶ X)) (v : Q ⟶ B)
    (F : NaturalAdditivePointFamily B X J) : NaturalAdditivePointFamily Q X J :=
  ⟨⟨fun T p x => F.1.1 T (p ≫ v) x, by
    intro T U a p x
    simpa only [Category.assoc] using F.1.2 T U a (p ≫ v) x⟩,
    fun T p x y => F.2 T (p ≫ v) x y⟩

theorem restrictNaturalAdditiveFamily_injective {S : Scheme.{0}} {Q B X : Over S}
    (J : ∀ T : Over S, AddCommGroup (T ⟶ X)) (v : Q ⟶ B)
    [Flat v.left] [Surjective v.left] [QuasiCompact v.left] :
    Function.Injective (restrictNaturalAdditiveFamily J (X := X) v) := by
  intro F G hFG
  apply Subtype.ext
  apply Subtype.ext
  funext T p x
  let π := pullback.snd v.left p.left
  let τ := pullback.fst v.left p.left
  have h : τ ≫ v.left = π ≫ p.left := pullback.condition
  let P : Over S := Over.mk (π ≫ T.hom)
  let a : P ⟶ Q := Over.homMk τ (by
    change τ ≫ Q.hom = π ≫ T.hom
    rw [← Over.w v, ← Category.assoc, h, Category.assoc, Over.w p])
  let i : P ⟶ T := Over.homMk π rfl
  have he : a ≫ v = i ≫ p := Over.OverMorphism.ext h
  let _ : EffectiveEpi i.left := inferInstanceAs (EffectiveEpi π)
  have heq := congrArg (fun R : NaturalAdditivePointFamily Q X J => R.1.1 P a (i ≫ x)) hFG
  change F.1.1 P (a ≫ v) (i ≫ x) = G.1.1 P (a ≫ v) (i ≫ x) at heq
  apply Over.OverMorphism.ext
  apply (cancel_epi i.left).mp
  have hh : i ≫ F.1.1 T p x = i ≫ G.1.1 T p x := by
    rw [F.1.2, G.1.2, ← he]
    exact heq
  exact congrArg (fun r : P ⟶ X => r.left) hh

section
variable {S : Scheme.{0}} {Q B X : Over S}
variable (J : ∀ T : Over S, AddCommGroup (T ⟶ X))
variable (hn : ∀ (T U : Over S) (a : T ⟶ U) (x y : U ⟶ X),
  a ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (a ≫ x) (a ≫ y))

def naturalEndRestrict (v : Q ⟶ B) :
    ↥(naturalAdditiveEndSubring (B := B) J hn) →+*
      ↥(naturalAdditiveEndSubring (B := Q) J hn) := by
  let eB := naturalAdditiveEndEquiv (B := B) J hn
  let eQ := naturalAdditiveEndEquiv (B := Q) J hn
  refine {
    toFun := fun a => eQ (restrictNaturalAdditiveFamily J v (eB.symm a))
    map_one' := ?_
    map_mul' := ?_
    map_zero' := ?_
    map_add' := ?_ }
  · have hB : eB (naturalAdditiveFamilyOne (B := B) J) = 1 := rfl
    rw [← hB, Equiv.symm_apply_apply] <;> rfl
  · intro a b
    obtain ⟨P, rfl⟩ := eB.surjective a
    obtain ⟨R, rfl⟩ := eB.surjective b
    have hPR : eB P * eB R = eB (naturalAdditiveFamilyMul J P R) := rfl
    simp only [hPR, Equiv.symm_apply_apply] <;> rfl
  · have hB : eB (naturalAdditiveFamilyZero (B := B) J hn) = 0 := rfl
    rw [← hB, Equiv.symm_apply_apply] <;> rfl
  · intro a b
    obtain ⟨P, rfl⟩ := eB.surjective a
    obtain ⟨R, rfl⟩ := eB.surjective b
    have hPR : eB P + eB R = eB (naturalAdditiveFamilyAdd J hn P R) := rfl
    simp only [hPR, Equiv.symm_apply_apply] <;> rfl

def naturalEndRestrictEquiv (v : Q ⟶ B)
    [Flat v.left] [Surjective v.left] [QuasiCompact v.left]
    (hs : Function.Surjective (restrictNaturalAdditiveFamily J (X := X) v)) :
    ↥(naturalAdditiveEndSubring (B := B) J hn) ≃+*
      ↥(naturalAdditiveEndSubring (B := Q) J hn) := by
  let eB := naturalAdditiveEndEquiv (B := B) J hn
  let eQ := naturalAdditiveEndEquiv (B := Q) J hn
  exact RingEquiv.ofBijective (naturalEndRestrict J hn v)
    ⟨eQ.injective.comp ((restrictNaturalAdditiveFamily_injective J (X := X) v).comp eB.symm.injective),
      eQ.surjective.comp (hs.comp eB.symm.surjective)⟩
end

theorem naturalEndRestrictEquiv_of_level_three
    (K : Type) [Field K] [NumberField K] (g : ℕ) (hg : 1 ≤ g)
    (X : Over (Spec (CommRingCat.of K)))
    (J : ∀ T : Over (Spec (CommRingCat.of K)), AddCommGroup (T ⟶ X))
    (hAV : IsProper X.hom ∧ Smooth X.hom ∧ GeometricallyConnected X.hom ∧
      ∀ (T U : Over (Spec (CommRingCat.of K))) (a : T ⟶ U) (x y : U ⟶ X),
        a ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (a ≫ x) (a ≫ y))
    (hx : topologicalKrullDim X.left = g)
    (L : IntermediateField K (AlgebraicClosure K)) (hL : FiniteDimensional K L)
    (v : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (hv : v.left = Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K))))
    (h3 : ∀ h : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))), h ≫ v = v →
      let _ := J (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))))
      ∀ x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) ⟶ X,
        3 • x = 0 → h ≫ x = x) :
    let BB := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))
    let QQ := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    Nonempty (↥(naturalAdditiveEndSubring (B := BB) J hAV.2.2.2) ≃+*
      ↥(naturalAdditiveEndSubring (B := QQ) J hAV.2.2.2)) := by
  classical
  let BB := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))
  let QQ := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
  have hflat : Flat v.left := by
    rw [hv]
    exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat L (AlgebraicClosure K))))
  have hsurj : Surjective v.left := by
    rw [hv]
    constructor
    intro x
    exact ⟨IsLocalRing.closedPoint (AlgebraicClosure K), Subsingleton.elim (α := PrimeSpectrum L) _ _⟩
  have hqc : QuasiCompact v.left := by
    rw [hv]
    exact inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K)))))
  have hs : Function.Surjective (restrictNaturalAdditiveFamily J (X := X) v) := by
    intro P
    obtain ⟨r, hr, he⟩ := Conjectures.Erdos.MerelFixedFieldDescent K g hg X J hAV hx L hL v hv
      P.1.1 ⟨P.1.2,P.2⟩ (fun h hh =>
        Conjectures.Erdos.MerelEndomorphismInvariance K g hg X J hAV hx h (h3 h hh)
          P.1.1 ⟨P.1.2,P.2⟩)
    refine ⟨⟨⟨r,hr.1⟩,hr.2⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    funext T p x
    exact he T p x
  exact ⟨naturalEndRestrictEquiv J hAV.2.2.2 v hs⟩

end
end DotTwoMerel

end Src_DotTwoOfficialEndDescent

section Src_DotTwoRationalTateMarkTransportDraft

open scoped TensorProduct

namespace DotTwoMerel

noncomputable section

section FixedOperators

variable {S M N G : Type*} [CommRing S]
variable [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]

def fixedOperatorSubmodule (f : G → Module.End S M) (P : G → Prop) : Submodule S M where
  carrier := {y | ∀ g, P g → f g y = y}
  zero_mem' := fun g _ => (f g).map_zero; add_mem' := by
    intro y z hy hz g hg
    exact ((f g).map_add y z).trans (congrArg₂ (· + ·) (hy g hg) (hz g hg))
  smul_mem' := by
    intro s y hy g hg
    exact ((f g).map_smul s y).trans (congrArg (s • ·) (hy g hg))

theorem fixedOperatorSubmodule_map_eq
    (f : G → Module.End S M) (f' : G → Module.End S N) (P : G → Prop)
    (e : M ≃ₗ[S] N) (he : ∀ g, e.toLinearMap.comp (f g) = (f' g).comp e.toLinearMap) :
    (fixedOperatorSubmodule f P).map e.toLinearMap = fixedOperatorSubmodule f' P := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    change ∀ g, P g → f' g (e x) = e x
    change ∀ g, P g → f g x = x at hx
    intro g hg
    have h : e (f g x) = f' g (e x) := DFunLike.congr_fun (he g) x
    exact h.symm.trans (congrArg e (hx g hg))
  · intro hy
    obtain ⟨x, rfl⟩ := e.surjective y
    change ∀ g, P g → f' g (e x) = e x at hy
    apply Submodule.mem_map.mpr
    refine ⟨x, ?_, rfl⟩
    change ∀ g, P g → f g x = x
    intro g hg
    have h : e (f g x) = f' g (e x) := DFunLike.congr_fun (he g) x
    exact e.injective (h.trans (hy g hg))

end FixedOperators

section Native

variable {G H A B : Type*} [Monoid G] [Monoid H]
variable [AddCommGroup A] [AddCommGroup B]
variable [DistribMulAction G A] [DistribMulAction H B]
variable (ℓ : ℕ) [Fact ℓ.Prime]

abbrev RationalNativeTate (A : Type*) [AddCommGroup A] :=
  ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ A

abbrev nativeRationalTateAction (g : G) : Module.End ℚ_[ℓ] (RationalNativeTate ℓ A) :=
  (nativeTateAction ℓ G A g).baseChange ℚ_[ℓ]

abbrev nativeRationalTateFixed (P : G → Prop) : Submodule ℚ_[ℓ] (RationalNativeTate ℓ A) :=
  fixedOperatorSubmodule (fun g : G => nativeRationalTateAction (A := A) ℓ g) P

abbrev nativeRationalTateCongr (e : A ≃+ B) :
    RationalNativeTate ℓ A ≃ₗ[ℚ_[ℓ]] RationalNativeTate ℓ B :=
  (TateModule.congr ℓ e).baseChange ℤ_[ℓ] ℚ_[ℓ] (TateModule ℓ A) (TateModule ℓ B)

theorem nativeRationalTateAction_intertwines_addEquiv
    (e : A ≃+ B) (g : G) (h : H) (he : ∀ a, e (g • a) = h • e a) :
    (nativeRationalTateCongr ℓ e).toLinearMap.comp (nativeRationalTateAction (A := A) ℓ g) =
      (nativeRationalTateAction (A := B) ℓ h).comp (nativeRationalTateCongr ℓ e).toLinearMap := by
  have hi := nativeTateAction_intertwines_addEquiv ℓ e g h he
  have hQ := congrArg (fun d : TateModule ℓ A →ₗ[ℤ_[ℓ]] TateModule ℓ B => d.baseChange ℚ_[ℓ]) hi
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hQ
  exact hQ

def nativeRationalTateFixedEquiv (σ : G → H) (P : G → Prop) (e : A ≃+ B)
    (he : ∀ g a, e (g • a) = σ g • e a) :
    nativeRationalTateFixed (A := A) ℓ P ≃ₗ[ℚ_[ℓ]]
      fixedOperatorSubmodule (fun g : G => nativeRationalTateAction (A := B) ℓ (σ g)) P :=
  (nativeRationalTateCongr ℓ e).ofSubmodules _ _
    (fixedOperatorSubmodule_map_eq _ _ P (nativeRationalTateCongr ℓ e) fun g =>
      nativeRationalTateAction_intertwines_addEquiv ℓ e g (σ g) (he g))

theorem nativeRationalTateFixedEquiv_intertwines
    (σ : G → H) (P : G → Prop) (e : A ≃+ B) (he : ∀ g a, e (g • a) = σ g • e a)
    (g : G)
    (ha : nativeRationalTateFixed (A := A) ℓ P ≤
      (nativeRationalTateFixed (A := A) ℓ P).comap (nativeRationalTateAction (A := A) ℓ g))
    (hb : let Q := fixedOperatorSubmodule (fun t : G => nativeRationalTateAction (A := B) ℓ (σ t)) P
      Q ≤ Q.comap (nativeRationalTateAction (A := B) ℓ (σ g))) :
    (nativeRationalTateFixedEquiv ℓ σ P e he).toLinearMap.comp
      ((nativeRationalTateAction (A := A) ℓ g).restrict ha) =
      ((nativeRationalTateAction (A := B) ℓ (σ g)).restrict hb).comp
        (nativeRationalTateFixedEquiv ℓ σ P e he).toLinearMap := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  change nativeRationalTateCongr ℓ e (nativeRationalTateAction (A := A) ℓ g y.1) =
    nativeRationalTateAction (A := B) ℓ (σ g) (nativeRationalTateCongr ℓ e y.1)
  exact DFunLike.congr_fun
    (nativeRationalTateAction_intertwines_addEquiv ℓ e g (σ g) (he g)) y.1

theorem nativeRationalTateFixed_eq_generatorKernel
    (P : G → Prop) (s : G) (hsP : P s)
    (hs : ∀ x : TateModule ℓ A, nativeTateAction ℓ G A s x = x →
      ∀ g, P g → nativeTateAction ℓ G A g x = x) :
    nativeRationalTateFixed (A := A) ℓ P =
      ((nativeTateAction ℓ G A s - 1).baseChange ℚ_[ℓ]).ker := by
  ext y
  change (∀ g, P g → nativeRationalTateAction (A := A) ℓ g y = y) ↔
    y ∈ ((nativeTateAction ℓ G A s - 1).baseChange ℚ_[ℓ]).ker
  have h := baseChange_fixed_eq_common_fixed_of_fractionRing
    (R := ℤ_[ℓ]) (F := ℚ_[ℓ]) (fun g => nativeTateAction ℓ G A g) P s hsP hs y
  rw [LinearMap.baseChange_sub, LinearMap.baseChange_one, LinearMap.mem_ker]
  change (∀ g, P g → nativeRationalTateAction (A := A) ℓ g y = y) ↔
    nativeRationalTateAction (A := A) ℓ s y - y = 0
  exact h.symm.trans sub_eq_zero.symm

end Native

end

end DotTwoMerel

end Src_DotTwoRationalTateMarkTransportDraft

section Src_DotTwoTamePort013

noncomputable section

universe u v

namespace TameAbhyankar.SGA1.TameInertiaRamification

open RamificationTheory.HilbertRamification
open RamificationTheory.HilbertRamification.ValuationSubring

private theorem residue_natCast_eq_zero_of_ramification_prime_order
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring L)
    (ell : ℕ) (sigma : ramificationGroup K V)
    (hsigmaOrder : orderOf sigma = ell) (hsigma : sigma ≠ 1) :
    (ell : IsLocalRing.ResidueField V) = 0 := by
  have hsigmaAut :
      (((sigma : inertiaGroup K V) : decompositionGroup K V) :
        L ≃ₐ[K] L) ≠ 1 := by
    intro h
    apply hsigma
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact h
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hsigmaAut
  let g : L ≃ₐ[K] L :=
    ((sigma : inertiaGroup K V) : decompositionGroup K V)
  let y : L := g x - x
  have hy : y ≠ 0 := sub_ne_zero.mpr hx
  let yu : Lˣ := Units.mk0 y hy
  have hsigmaPow : sigma ^ ell = 1 := by
    rw [← hsigmaOrder]
    exact pow_orderOf_eq_one sigma
  have hgPow : g ^ ell = 1 := by
    have h := congrArg
      (fun tau : ramificationGroup K V ↦
        (((tau : inertiaGroup K V) : decompositionGroup K V) :
          L ≃ₐ[K] L)) hsigmaPow
    simpa [g] using h
  let quotient (i : ℕ) : Lˣ :=
    automorphismUnitQuotient K V
      (((sigma ^ i : ramificationGroup K V) : inertiaGroup K V) :
        decompositionGroup K V) yu
  have hprincipal (i : ℕ) : quotient i ∈ V.principalUnitGroup :=
    (mem_ramificationGroup_iff K V
      ((sigma ^ i : ramificationGroup K V) : inertiaGroup K V)).mp
        (sigma ^ i).property yu
  let quotientUnit (i : ℕ) : V.unitGroup :=
    ⟨quotient i, V.principal_units_le_units (hprincipal i)⟩
  let quotientV (i : ℕ) : V :=
    (V.unitGroupMulEquiv (quotientUnit i) : Vˣ)
  have hquotientV_coe (i : ℕ) :
      (quotientV i : L) = (quotient i : L) := by
    rfl
  have hresidue (i : ℕ) :
      IsLocalRing.residue V (quotientV i) = 1 := by
    have hker : quotientUnit i ∈ V.unitGroupToResidueFieldUnits.ker := by
      rw [V.ker_unitGroupToResidueFieldUnits]
      exact hprincipal i
    have hunit := MonoidHom.mem_ker.mp hker
    have hcoe := congrArg Units.val hunit
    change IsLocalRing.residue V
      (V.unitGroupMulEquiv (quotientUnit i) : V) = 1 at hcoe
    simpa only [quotientV] using hcoe
  have hsumField :
      ∑ i ∈ Finset.range ell, (quotient i : L) = 0 := by
    calc
      ∑ i ∈ Finset.range ell, (quotient i : L) =
          ∑ i ∈ Finset.range ell, (g ^ i) y / y := by
        apply Finset.sum_congr rfl
        intro i _hi
        simp only [quotient, automorphismUnitQuotient,
          Units.val_div_eq_div_val, Units.coe_mapEquiv, yu]
        rfl
      _ = (∑ i ∈ Finset.range ell, (g ^ i) y) / y := by
        rw [Finset.sum_div]
      _ = (∑ i ∈ Finset.range ell,
          ((g ^ (i + 1)) x - (g ^ i) x)) / y := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _hi
        simp [y, map_sub, pow_succ, AlgEquiv.mul_apply]
      _ = ((g ^ ell) x - (g ^ 0) x) / y := by
        congr 1
        exact Finset.sum_range_sub (fun i ↦ (g ^ i) x) ell
      _ = 0 := by
        rw [hgPow]
        simp only [pow_zero, sub_self, zero_div]
  have hsumV : ∑ i ∈ Finset.range ell, quotientV i = 0 := by
    apply V.subtype_injective
    rw [map_sum, map_zero]
    change ∑ i ∈ Finset.range ell, (quotientV i : L) = 0
    simpa only [hquotientV_coe] using hsumField
  have hsumResidue := congrArg (IsLocalRing.residue V) hsumV
  simpa only [map_sum, map_zero, hresidue, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] using hsumResidue

theorem ramificationGroup_eq_bot_of_residue_charZero
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring L) [CharZero (IsLocalRing.ResidueField V)]
    [Finite (ramificationGroup K V)] :
    ramificationGroup K V = ⊥ := by
  apply (Subgroup.eq_bot_iff_card (ramificationGroup K V)).2
  by_contra hcard
  obtain ⟨ell, hell, helldvd⟩ := Nat.exists_prime_and_dvd hcard
  let : Fact ell.Prime := ⟨hell⟩
  obtain ⟨sigma, hsigmaOrder⟩ :=
    exists_prime_orderOf_dvd_card'
      (G := ramificationGroup K V) ell helldvd
  have hsigmaOne : sigma = 1 := by
    by_contra hsigma
    have hellZero : (ell : IsLocalRing.ResidueField V) = 0 :=
      residue_natCast_eq_zero_of_ramification_prime_order
        K V ell sigma hsigmaOrder hsigma
    exact (Nat.cast_ne_zero.mpr hell.ne_zero) hellZero
  have : ell = 1 := by
    rw [← hsigmaOrder, hsigmaOne, orderOf_one]
  exact hell.ne_one this

theorem ramificationGroup_isPGroup_of_residue_charP
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring L) (p : ℕ)
    [Fact p.Prime] [CharP (IsLocalRing.ResidueField V) p]
    [Finite (ramificationGroup K V)] :
    IsPGroup p (ramificationGroup K V) := by
  rw [IsPGroup.iff_orderOf]
  intro sigma
  refine ⟨(orderOf sigma).primeFactorsList.length, ?_⟩
  apply Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos sigma).ne'
  intro ell hell hellDvd
  let tau : ramificationGroup K V := sigma ^ (orderOf sigma / ell)
  have htauOrder : orderOf tau = ell := by
    exact orderOf_pow_orderOf_div (orderOf_pos sigma).ne' hellDvd
  by_contra hne
  have htauOne : tau = 1 := by
    by_contra htau
    have hellZero : (ell : IsLocalRing.ResidueField V) = 0 :=
      residue_natCast_eq_zero_of_ramification_prime_order
        K V ell tau htauOrder htau
    have hpDvd : p ∣ ell :=
      (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField V) p ell).mp
        hellZero
    have hpEq : p = ell := by
      rcases hell.eq_one_or_self_of_dvd p hpDvd with hpOne | hpEq
      · exact False.elim ((Fact.out : p.Prime).ne_one hpOne)
      · exact hpEq
    exact hne hpEq.symm
  have : ell = 1 := by
    rw [← htauOrder, htauOne, orderOf_one]
  exact hell.ne_one this

end TameAbhyankar.SGA1.TameInertiaRamification

end

end Src_DotTwoTamePort013

section Src_DotTwoTamePort017

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace NeronModelInfra

variable {B X : Scheme.{u}} {f : X ⟶ B}

def schemeHomOverNpow (β : SchemeHomOver f f) : ℕ → SchemeHomOver f f
  | 0 => schemeHomOverId f
  | i + 1 => schemeHomOverComp (schemeHomOverNpow β i) β

@[simp] theorem schemeHomOverNpow_zero (β : SchemeHomOver f f) :
    schemeHomOverNpow β 0 = schemeHomOverId f := rfl

@[simp] theorem schemeHomOverNpow_succ (β : SchemeHomOver f f) (i : ℕ) :
    schemeHomOverNpow β (i + 1) = schemeHomOverComp (schemeHomOverNpow β i) β := rfl

end NeronModelInfra

namespace GoodReductionJacobian
namespace RelativeGroupLaw

section General

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
abbrev pointCommGroup (G : RelativeGroupLaw R f) (hc : G.IsCommutative) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) : CommGroup (SchemeHomOver t f) :=
  { G.pointGroup t with mul_comm := fun x y => hc.mul_comm t x y }

section PointEvaluationMultiplication

variable (L : RelativeGroupLaw R f)


theorem pointEval_nsmul_mul (hc : L.IsCommutative) (n : ℕ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R))
    (x y : SchemeHomOver t f) :
    (NeronModelInfra.schemeHomOverComp (L.mul t x y) (L.nsmul f n RelativeGroupLaw.idPoint)) =
      L.mul t ((NeronModelInfra.schemeHomOverComp x (L.nsmul f n RelativeGroupLaw.idPoint))) ((NeronModelInfra.schemeHomOverComp y (L.nsmul f n RelativeGroupLaw.idPoint)))
        := by
  induction n with
  | zero =>
      change (NeronModelInfra.schemeHomOverComp (L.mul t x y) (L.one f)) = L.mul t ((NeronModelInfra.schemeHomOverComp x (L.one f))) ((NeronModelInfra.schemeHomOverComp y (L.one f)))
      rw [pointEval_one, pointEval_one, pointEval_one, L.one_mul]
  | succ n ih =>
      rw [RelativeGroupLaw.nsmul_succ, pointEval_mul, pointEval_mul, pointEval_mul, ih,
        pointEval_idPoint, pointEval_idPoint, pointEval_idPoint]
      let _ : CommGroup (SchemeHomOver t f) := L.pointCommGroup hc t
      change ((NeronModelInfra.schemeHomOverComp x (L.nsmul f n RelativeGroupLaw.idPoint)) * ((NeronModelInfra.schemeHomOverComp y (L.nsmul f n
        RelativeGroupLaw.idPoint)))) * (x * y) =
        ((NeronModelInfra.schemeHomOverComp x (L.nsmul f n RelativeGroupLaw.idPoint)) * x) * ((NeronModelInfra.schemeHomOverComp y (L.nsmul f n RelativeGroupLaw.idPoint))
          * y)
      exact mul_mul_mul_comm _ _ _ _

end PointEvaluationMultiplication

def endAeval (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (β : SchemeHomOver f f)
    (p : Polynomial ℤ) : SchemeHomOver f f :=
  letI := G.pointCommGroup hc f
  ∏ i ∈ Finset.range (p.natDegree + 1), NeronModelInfra.schemeHomOverNpow β i ^ p.coeff i

theorem endAeval_X (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (β : SchemeHomOver f f) :
    G.endAeval hc β Polynomial.X = β := by
  let := G.pointCommGroup hc f
  unfold endAeval
  rw [Polynomial.natDegree_X, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero, Polynomial.coeff_X_zero, Polynomial.coeff_X_one, zpow_zero, zpow_one,
    MulOneClass.one_mul, MulOneClass.one_mul, NeronModelInfra.schemeHomOverNpow_succ,
    NeronModelInfra.schemeHomOverNpow_zero, NeronModelInfra.schemeHomOverComp_id_left]

abbrev endKer (G : RelativeGroupLaw R f) (β : SchemeHomOver f f) : Scheme.{u} :=
  pullback β.1 (G.one (𝟙 (Spec (CommRingCat.of R)))).1

abbrev endKerStr (G : RelativeGroupLaw R f) (β : SchemeHomOver f f) :
    G.endKer β ⟶ Spec (CommRingCat.of R) :=
  pullback.snd β.1 (G.one (𝟙 (Spec (CommRingCat.of R)))).1

abbrev endKerι (G : RelativeGroupLaw R f) (β : SchemeHomOver f f) : G.endKer β ⟶ A :=
  pullback.fst β.1 (G.one (𝟙 (Spec (CommRingCat.of R)))).1

theorem endKer_nsmul_idPoint (G : RelativeGroupLaw R f) (n : ℕ) :
    G.endKer (G.nsmul f n idPoint) = G.schemeKer n :=
  rfl

theorem endKerι_comp (G : RelativeGroupLaw R f) (β : SchemeHomOver f f) :
    G.endKerι β ≫ β.1 = G.endKerStr β ≫ (G.one (𝟙 (Spec (CommRingCat.of R)))).1 :=
  pullback.condition

theorem endKerι_comp_base (G : RelativeGroupLaw R f) (β : SchemeHomOver f f) :
    G.endKerι β ≫ f = G.endKerStr β := by
  calc G.endKerι β ≫ f = G.endKerι β ≫ (β.1 ≫ f) := by rw [β.2]
    _ = (G.endKerStr β ≫ (G.one (𝟙 (Spec (CommRingCat.of R)))).1) ≫ f := by
        rw [← Category.assoc, endKerι_comp]
    _ = G.endKerStr β := by rw [Category.assoc, (G.one _).2, Category.comp_id]

end General

section Field

variable {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}

def endDegree (G : RelativeGroupLaw K f) (β : SchemeHomOver f f) : ℕ := by
  classical
  exact if IsFinite (G.endKerStr β) then (G.endKerStr β).finrank (IsLocalRing.closedPoint K) else 0

theorem endDegree_of_isFinite (G : RelativeGroupLaw K f) (β : SchemeHomOver f f)
    [h : IsFinite (G.endKerStr β)] :
    G.endDegree β = (G.endKerStr β).finrank (IsLocalRing.closedPoint K) := by
  rw [endDegree, ite_eq_left h]

theorem endDegree_of_not_isFinite (G : RelativeGroupLaw K f) (β : SchemeHomOver f f)
    (h : ¬ IsFinite (G.endKerStr β)) : G.endDegree β = 0 := by
  rw [endDegree, ite_eq_right h]

instance isIso_endKerStr_schemeHomOverId (G : RelativeGroupLaw K f) :
    IsIso (G.endKerStr (schemeHomOverId f)) := by
  change IsIso (pullback.snd (𝟙 A) (G.one (𝟙 (Spec (CommRingCat.of K)))).1)
  infer_instance

theorem endDegree_schemeHomOverId (G : RelativeGroupLaw K f) :
    G.endDegree (schemeHomOverId f) = 1 := by
  have : IsFinite (G.endKerStr (schemeHomOverId f)) := inferInstance
  rw [endDegree_of_isFinite]
  exact congrFun (Scheme.Hom.finrank_eq_one_of_isIso _) _

end Field

end RelativeGroupLaw
end GoodReductionJacobian

end

end Src_DotTwoTamePort017

section Src_DotTwoTamePort057

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselFactorization_exists_mem_finset_dvd_all
    {R : Type*} [Monoid R] [PreValuationRing R] {s : Finset R}
    (hs : s.Nonempty) :
    ∃ π ∈ s, ∀ x ∈ s, π ∣ x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rcases hs with ⟨x, hx⟩
      exact (Finset.notMem_empty x hx).elim
  | @insert a s ha ih =>
      by_cases hs' : s.Nonempty
      · rcases ih hs' with ⟨π, hπs, hπall⟩
        rcases ValuationRing.dvd_total π a with hπa | haπ
        · refine ⟨π, Finset.mem_insert_of_mem hπs, ?_⟩
          intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hxs
          · exact hπa
          · exact hπall x hxs
        · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
          intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hxs
          · exact dvd_refl _
          · exact dvd_trans haπ (hπall x hxs)
      · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
        intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hxs
        · exact dvd_refl _
        · exact False.elim (hs' ⟨x, hxs⟩)

def henselFactorization_twoPolynomialCoeffFinset
    {R : Type*} [Semiring R] (P Q : R[X]) : Finset R := by
  classical
  exact P.support.image (fun n => P.coeff n) ∪
    Q.support.image (fun n => Q.coeff n)

theorem henselFactorization_mem_twoPolynomialCoeffFinset_left
    {R : Type*} [Semiring R] {P Q : R[X]} {n : ℕ}
    (hn : n ∈ P.support) :
    P.coeff n ∈ henselFactorization_twoPolynomialCoeffFinset P Q := by
  classical
  unfold henselFactorization_twoPolynomialCoeffFinset
  exact Finset.mem_union.mpr
    (Or.inl (Finset.mem_image.mpr ⟨n, hn, rfl⟩))

theorem henselFactorization_mem_twoPolynomialCoeffFinset_right
    {R : Type*} [Semiring R] {P Q : R[X]} {n : ℕ}
    (hn : n ∈ Q.support) :
    Q.coeff n ∈ henselFactorization_twoPolynomialCoeffFinset P Q := by
  classical
  unfold henselFactorization_twoPolynomialCoeffFinset
  exact Finset.mem_union.mpr
    (Or.inr (Finset.mem_image.mpr ⟨n, hn, rfl⟩))

theorem henselFactorization_ne_zero_of_mem_twoPolynomialCoeffFinset
    {R : Type*} [Semiring R] {P Q : R[X]} {x : R}
    (hx : x ∈ henselFactorization_twoPolynomialCoeffFinset P Q) :
    x ≠ 0 := by
  classical
  unfold henselFactorization_twoPolynomialCoeffFinset at hx
  rw [Finset.mem_union] at hx
  rcases hx with hx | hx
  · rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
    simpa [Polynomial.mem_support_iff] using hn
  · rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
    simpa [Polynomial.mem_support_iff] using hn

theorem henselFactorization_exists_coeff_dvd_all_two_polynomials
    {R : Type*} [CommRing R] [PreValuationRing R] {P Q : R[X]}
    (hs : (henselFactorization_twoPolynomialCoeffFinset P Q).Nonempty) :
    ∃ π ∈ henselFactorization_twoPolynomialCoeffFinset P Q,
      (∀ n : ℕ, π ∣ P.coeff n) ∧
        (∀ n : ℕ, π ∣ Q.coeff n) := by
  classical
  rcases henselFactorization_exists_mem_finset_dvd_all
      (R := R) (s := henselFactorization_twoPolynomialCoeffFinset P Q) hs with
    ⟨π, hπ, hπall⟩
  refine ⟨π, hπ, ?_, ?_⟩
  · intro n
    by_cases hn : n ∈ P.support
    · exact hπall (P.coeff n)
        (henselFactorization_mem_twoPolynomialCoeffFinset_left
          (P := P) (Q := Q) hn)
    · rw [Polynomial.notMem_support_iff.mp hn]
      exact dvd_zero π
  · intro n
    by_cases hn : n ∈ Q.support
    · exact hπall (Q.coeff n)
        (henselFactorization_mem_twoPolynomialCoeffFinset_right
          (P := P) (Q := Q) hn)
    · rw [Polynomial.notMem_support_iff.mp hn]
      exact dvd_zero π

theorem henselFactorization_exists_coeff_mem_ideal_dvd_all_two_polynomials
    {R : Type*} [CommRing R] [PreValuationRing R] {I : Ideal R}
    {P Q : R[X]}
    (hP : ∀ n : ℕ, P.coeff n ∈ I)
    (hQ : ∀ n : ℕ, Q.coeff n ∈ I)
    (hs : (henselFactorization_twoPolynomialCoeffFinset P Q).Nonempty) :
    ∃ π ∈ I,
      π ∈ henselFactorization_twoPolynomialCoeffFinset P Q ∧
        (∀ n : ℕ, π ∣ P.coeff n) ∧
          (∀ n : ℕ, π ∣ Q.coeff n) := by
  classical
  rcases henselFactorization_exists_coeff_dvd_all_two_polynomials
      (R := R) (P := P) (Q := Q) hs with
    ⟨π, hπcoeff, hπP, hπQ⟩
  have hπI : π ∈ I := by
    unfold henselFactorization_twoPolynomialCoeffFinset at hπcoeff
    rw [Finset.mem_union] at hπcoeff
    rcases hπcoeff with hπleft | hπright
    · rcases Finset.mem_image.mp hπleft with ⟨n, _hn, hnπ⟩
      rw [← hnπ]
      exact hP n
    · rcases Finset.mem_image.mp hπright with ⟨n, _hn, hnπ⟩
      rw [← hnπ]
      exact hQ n
  exact ⟨π, hπI, hπcoeff, hπP, hπQ⟩

theorem henselFactorization_exists_coeff_mem_ideal_minimum_factor_two_polynomials
    {R : Type*} [CommRing R] [PreValuationRing R] {I : Ideal R}
    {P Q : R[X]}
    (hP : ∀ n : ℕ, P.coeff n ∈ I)
    (hQ : ∀ n : ℕ, Q.coeff n ∈ I)
    (hs : (henselFactorization_twoPolynomialCoeffFinset P Q).Nonempty) :
    ∃ π ∈ I,
      π ∈ henselFactorization_twoPolynomialCoeffFinset P Q ∧
        (∃ P' : R[X], P = Polynomial.C π * P') ∧
          (∃ Q' : R[X], Q = Polynomial.C π * Q') := by
  classical
  rcases henselFactorization_exists_coeff_mem_ideal_dvd_all_two_polynomials
      (R := R) (I := I) (P := P) (Q := Q) hP hQ hs with
    ⟨π, hπI, hπcoeff, hπP, hπQ⟩
  refine ⟨π, hπI, hπcoeff, ?_, ?_⟩
  · exact henselFactorization_exists_factor_of_coeff_mem_span_singleton
      (a := π) (P := P) (by
        intro n
        rw [Ideal.mem_span_singleton]
        exact hπP n)
  · exact henselFactorization_exists_factor_of_coeff_mem_span_singleton
      (a := π) (P := Q) (by
        intro n
        rw [Ideal.mem_span_singleton]
        exact hπQ n)

theorem henselFactorization_exists_pi_factor_initial_errors_of_nonempty
    {R : Type*} [CommRing R] [IsLocalRing R] [PreValuationRing R]
    {f g0 h0 a b : R[X]}
    (herr : ∀ n : ℕ, (f - g0 * h0).coeff n ∈
      IsLocalRing.maximalIdeal R)
    (hbezerr : ∀ n : ℕ, (a * g0 + b * h0 - 1).coeff n ∈
      IsLocalRing.maximalIdeal R)
    (hs :
      (henselFactorization_twoPolynomialCoeffFinset
        (f - g0 * h0) (a * g0 + b * h0 - 1)).Nonempty) :
    ∃ π ∈ IsLocalRing.maximalIdeal R,
      π ∈ henselFactorization_twoPolynomialCoeffFinset
        (f - g0 * h0) (a * g0 + b * h0 - 1) ∧
        (∃ f1 : R[X], f - g0 * h0 = Polynomial.C π * f1) ∧
          (∃ e1 : R[X],
            a * g0 + b * h0 - 1 = Polynomial.C π * e1) := by
  exact henselFactorization_exists_coeff_mem_ideal_minimum_factor_two_polynomials
    (R := R) (I := IsLocalRing.maximalIdeal R)
    (P := f - g0 * h0) (Q := a * g0 + b * h0 - 1)
    herr hbezerr hs

theorem henselFactorization_exists_pi_factor_initial_errors_of_residue_lifts_of_nonempty
    {R : Type*} [CommRing R] [IsLocalRing R] [PreValuationRing R]
    {f g0 h0 a b : R[X]}
    {gbar hbar : (IsLocalRing.ResidueField R)[X]}
    (hfbar : f.map (IsLocalRing.residue R) = gbar * hbar)
    (hg0 : g0.map (IsLocalRing.residue R) = gbar)
    (hh0 : h0.map (IsLocalRing.residue R) = hbar)
    (hbez : (a * g0 + b * h0).map (IsLocalRing.residue R) = 1)
    (hs :
      (henselFactorization_twoPolynomialCoeffFinset
        (f - g0 * h0) (a * g0 + b * h0 - 1)).Nonempty) :
    ∃ π ∈ IsLocalRing.maximalIdeal R,
      π ∈ henselFactorization_twoPolynomialCoeffFinset
        (f - g0 * h0) (a * g0 + b * h0 - 1) ∧
        (∃ f1 : R[X], f - g0 * h0 = Polynomial.C π * f1) ∧
          (∃ e1 : R[X],
            a * g0 + b * h0 - 1 = Polynomial.C π * e1) := by
  exact henselFactorization_exists_pi_factor_initial_errors_of_nonempty
    (R := R) (f := f) (g0 := g0) (h0 := h0) (a := a) (b := b)
    (henselFactorization_coeff_mem_maximalIdeal_sub_mul_of_residue_lifts
      hfbar hg0 hh0)
    (henselFactorization_coeff_mem_maximalIdeal_sub_one_of_bezout_lift hbez)
    hs

theorem henselFactorization_left_eq_zero_of_twoPolynomialCoeffFinset_empty
    {R : Type*} [Semiring R] {P Q : R[X]}
    (h : henselFactorization_twoPolynomialCoeffFinset P Q = ∅) :
    P = 0 := by
  ext n
  by_cases hn : n ∈ P.support
  · have hmem :
        P.coeff n ∈ henselFactorization_twoPolynomialCoeffFinset P Q :=
      henselFactorization_mem_twoPolynomialCoeffFinset_left
        (P := P) (Q := Q) hn
    rw [h] at hmem
    exact (Finset.notMem_empty _ hmem).elim
  · exact Polynomial.notMem_support_iff.mp hn

theorem henselFactorization_right_eq_zero_of_twoPolynomialCoeffFinset_empty
    {R : Type*} [Semiring R] {P Q : R[X]}
    (h : henselFactorization_twoPolynomialCoeffFinset P Q = ∅) :
    Q = 0 := by
  ext n
  by_cases hn : n ∈ Q.support
  · have hmem :
        Q.coeff n ∈ henselFactorization_twoPolynomialCoeffFinset P Q :=
      henselFactorization_mem_twoPolynomialCoeffFinset_right
        (P := P) (Q := Q) hn
    rw [h] at hmem
    exact (Finset.notMem_empty _ hmem).elim
  · exact Polynomial.notMem_support_iff.mp hn

theorem henselFactorization_twoPolynomialCoeffFinset_empty_iff
    {R : Type*} [Semiring R] {P Q : R[X]} :
    henselFactorization_twoPolynomialCoeffFinset P Q = ∅ ↔ P = 0 ∧ Q = 0 := by
  classical
  constructor
  · intro h
    exact ⟨
      henselFactorization_left_eq_zero_of_twoPolynomialCoeffFinset_empty
        (P := P) (Q := Q) h,
      henselFactorization_right_eq_zero_of_twoPolynomialCoeffFinset_empty
        (P := P) (Q := Q) h⟩
  · rintro ⟨rfl, rfl⟩
    simp only [henselFactorization_twoPolynomialCoeffFinset,
      Polynomial.support_zero, Finset.image_empty, Finset.empty_union]

end Valuations
end AlgebraicNumberTheory

end

end Src_DotTwoTamePort057
