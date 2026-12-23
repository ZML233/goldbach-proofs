import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.Regular.SMul
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Over
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.Tactic.Ring
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Conjectures.Erdos.MerelMaximalWeil.M008
import Conjectures.Erdos.MerelMaximalWeil.M009
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M014

section Src_DotTwoNeronPort262

section ProofImplementation

open AlgebraicGeometry
open AlgebraicGeometry.ProjSpace
namespace AlgebraicCurves.Geometry.Projective.Proofs.ProjSpace_isPullback_map

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial
open HomogeneousLocalization TensorProduct

namespace AlgebraicGeometry
namespace ProjSpace

private noncomputable local instance gradedAlgebraNeronPort262L1 {σ : Type*} {R : Type*} [CommSemiring R] :

    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

section ProjBaseChange

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A] (n : ℕ)


def awayMapX (j : Fin (n + 1)) :
    Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j) →+* Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X j) :=
  (mvMapGraded_X R A n j ▸
    HomogeneousLocalization.Away.map (mvMapGraded R A n) (MvPolynomial.X j))

theorem awayMapX_mk_aux (j : Fin (n + 1))
    {y : MvPolynomial (Fin (n + 1)) A}
    (h : (mvMapGraded R A n) (MvPolynomial.X j) = y) (hy : y ∈ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) 1)
    (d : ℕ) (p : MvPolynomial (Fin (n + 1)) R) (hp : p ∈ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (d • 1)) :
    (h ▸ Away.map (mvMapGraded R A n) (MvPolynomial.X j))
        (Away.mk (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X_mem_one R n j) d p hp)
      = Away.mk (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) hy d ((mvMapGraded R A n) p)
          ((mvMapGraded R A n).map_mem hp) := by
  subst h
  exact Away.map_mk (mvMapGraded R A n) (X j)
    (X_mem_one R n j) d p hp

theorem awayMapX_mk (j : Fin (n + 1)) (d : ℕ)
    (p : MvPolynomial (Fin (n + 1)) R) (hp : p ∈ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (d • 1)) :
    awayMapX R A n j
        (Away.mk (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X_mem_one R n j) d p hp)
      = Away.mk (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X_mem_one A n j) d
          (MvPolynomial.map (algebraMap R A) p)
          ((mem_homogeneousSubmodule _ _).mpr
            (((mem_homogeneousSubmodule _ _).mp hp).map _)) := by
  exact awayMapX_mk_aux R A n j (mvMapGraded_X R A n j)
    (X_mem_one A n j) d p hp

theorem C_mem_zero {S : Type u} [CommRing S] (r : S) :
    (C r : MvPolynomial (Fin (n + 1)) S)
      ∈ homogeneousSubmodule (Fin (n + 1)) S ((0 : ℕ) • 1) := by
  rw [zero_smul]; exact (mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _ r)

theorem algebraMap_eq_mk_zero {S : Type u} [CommRing S]
    (j : Fin (n + 1)) (r : S) :
    algebraMap S (Away (homogeneousSubmodule (Fin (n + 1)) S) (X j)) r
      = Away.mk _ (X_mem_one S n j) 0 (C r)
          (C_mem_zero n r) := by
  refine HomogeneousLocalization.val_injective (𝒜 := homogeneousSubmodule (Fin (n + 1)) S)
    (Submonoid.powers (X j)) ?_
  rw [val_algebraMap, Away.val_mk, ← Localization.mk_one_eq_algebraMap]
  exact Localization.mk_eq_mk_iff.mpr
    (Localization.r_of_eq (by simp only [pow_zero, OneMemClass.coe_one, one_mul]))

theorem awayMapX_algebraMap (j : Fin (n + 1)) :
    (awayMapX R A n j).comp (algebraMap R (Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X j)))
      = (algebraMap A (Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X j))).comp (algebraMap R A) := by
  ext r
  rw [RingHom.comp_apply, RingHom.comp_apply, algebraMap_eq_mk_zero n j,
    algebraMap_eq_mk_zero n j (algebraMap R A r), awayMapX_mk,
    Away.val_mk, Away.val_mk, MvPolynomial.map_C]

theorem awayMapX_ratio (j k : Fin (n + 1)) :
    awayMapX R A n j (ratio R n j k)
      = ratio A n j k := by
  rw [ratio, awayMapX_mk, ratio]
  congr 1
  exact MvPolynomial.map_X _ k

section AwayChart

variable {S : Type u} [CommRing S] (j : Fin (n + 1))


theorem val_aeval_ratio_monomial (d : {k // k ≠ j} →₀ ℕ) (c : S) :
    (MvPolynomial.aeval (R := S) (fun k : {k // k ≠ j} => ratio S n j k.1)
        (MvPolynomial.monomial d c)).val
      = Localization.mk
          (c • ∏ k ∈ d.support, (X k.1 : MvPolynomial (Fin (n + 1)) S) ^ d k)
          (⟨(X j) ^ (∑ k ∈ d.support, d k), ∑ k ∈ d.support, d k, rfl⟩
            : Submonoid.powers (X j : MvPolynomial (Fin (n + 1)) S)) := by
  have hval : (HomogeneousLocalization.val : Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S) (X j) → _)
      = (algebraMap (Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S) (X j)) (Localization.Away (X j))) := rfl
  rw [aeval_monomial, Finsupp.prod, hval, map_mul, map_prod]
  simp only [map_pow, ratio, ← hval, Away.val_mk,
    val_algebraMap, ← Localization.mk_one_eq_algebraMap,
    Localization.mk_pow, Localization.mk_prod, Localization.mk_mul]
  congr 1
  · rw [MvPolynomial.smul_eq_C_mul]
  · refine Subtype.ext ?_
    push_cast
    simp only [Finset.prod_pow_eq_pow_sum, pow_one, one_mul]

theorem exponent_inj (N : ℕ) :
    Function.Injective fun d : {k // k ≠ j} →₀ ℕ =>
      d.mapDomain (Subtype.val : {k // k ≠ j} → Fin (n + 1))
        + Finsupp.single j (N - ∑ k ∈ d.support, d k) := by
  intro d d' h
  refine DFunLike.ext _ _ fun k => ?_
  have := DFunLike.congr_fun h k.1
  simp only [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (Ne.symm k.2), add_zero,
    Finsupp.mapDomain_apply_of_injective Subtype.val_injective] at this
  exact this

theorem aeval_ratio_injective :
    Function.Injective
      (MvPolynomial.aeval (R := S) (fun k : {k // k ≠ j} => ratio S n j k.1)
        : MvPolynomial {k // k ≠ j} S →ₐ[S] Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S) (X j)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro p hp
  replace hp := congrArg HomogeneousLocalization.val hp
  rw [HomogeneousLocalization.val_zero, MvPolynomial.as_sum p, map_sum,
    show (HomogeneousLocalization.val : Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S) (X j) → _)
      = (algebraMap (Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S) (X j)) (Localization.Away (X j))) from rfl, map_sum] at hp
  simp only [← show (HomogeneousLocalization.val : Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S) (X j) → _)
      = (algebraMap (Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S) (X j)) (Localization.Away (X j))) from rfl,
    val_aeval_ratio_monomial] at hp
  set N := (p.support.sup fun d => ∑ k ∈ d.support, d k) with hN
  let ι := algebraMap (MvPolynomial (Fin (n + 1)) S)
    (Localization.Away (X j : MvPolynomial (Fin (n + 1)) S))
  have hXcancel : ∀ q : MvPolynomial (Fin (n + 1)) S, X j * q = 0 → q = 0 := fun q hq =>
    (MvPolynomial.X_mul_cancel_left_iff (i := j)).mp (hq.trans (mul_zero _).symm)
  have hι : Function.Injective ι :=
    IsLocalization.injective (M := Submonoid.powers (X j : MvPolynomial (Fin (n+1)) S))
      _ (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff.mpr
        ⟨hXcancel, fun q hq => hXcancel q (mul_comm q _ ▸ hq)⟩))
  have hp' := congrArg (· * ι ((X j)^N)) hp
  simp only [zero_mul, Finset.sum_mul] at hp'
  have hterm : ∀ d ∈ p.support,
      Localization.mk (p.coeff d • ∏ k ∈ d.support, (X k.1 : MvPolynomial _ S) ^ d k)
          (⟨(X j)^(∑ k ∈ d.support, d k), _, rfl⟩
            : Submonoid.powers (X j : MvPolynomial _ S))
        * ι ((X j)^N)
      = ι ((p.coeff d • ∏ k ∈ d.support, (X k.1 : MvPolynomial _ S) ^ d k)
          * (X j)^(N - ∑ k ∈ d.support, d k)) := by
    intro d hd
    rw [show (ι ((X j)^N) : Localization.Away (X j : MvPolynomial (Fin (n+1)) S))
        = Localization.mk ((X j)^N) (1 : Submonoid.powers _) from
      (Localization.mk_one_eq_algebraMap _).symm,
      Localization.mk_mul, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    push_cast
    simp only [one_mul, mul_one]
    rw [mul_left_comm, ← pow_add,
      Nat.add_sub_cancel' (Finset.le_sup (f := fun d => ∑ k ∈ d.support, d k) hd)]
  rw [Finset.sum_congr rfl hterm, ← map_sum] at hp'
  replace hp' := hι (hp'.trans (map_zero ι).symm)
  have hform : ∀ d ∈ p.support,
      (p.coeff d • ∏ k ∈ d.support, (X k.1 : MvPolynomial (Fin (n+1)) S) ^ d k)
        * (X j)^(N - ∑ k ∈ d.support, d k)
      = (MvPolynomial.monomial
          (d.mapDomain Subtype.val + Finsupp.single j (N - ∑ k ∈ d.support, d k)))
          (p.coeff d) := by
    intro d _
    rw [MvPolynomial.monomial_eq, Finsupp.prod_add_index'
        (h := fun k e => (X k : MvPolynomial (Fin (n + 1)) S) ^ e)
        (fun k => pow_zero (X k)) (fun k a b => pow_add (X k) a b),
      show ((Finsupp.single j (N - ∑ k ∈ d.support, d k)).prod
            fun i e => (X i : MvPolynomial (Fin (n + 1)) S) ^ e)
          = (X j)^(N - ∑ k ∈ d.support, d k) from
        Finsupp.prod_single_index (pow_zero _),
      Finsupp.prod_mapDomain_index_inj Subtype.val_injective, Finsupp.prod,
      MvPolynomial.smul_eq_C_mul, mul_assoc]
  rw [Finset.sum_congr rfl hform] at hp'
  ext d₀
  by_cases hd₀ : d₀ ∈ p.support
  · have hcoef := congrArg (fun q : MvPolynomial (Fin (n + 1)) S => q.coeff (d₀.mapDomain
      Subtype.val
      + Finsupp.single j (N - ∑ k ∈ d₀.support, d₀ k))) hp'
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      AddMonoidAlgebra.coeff_zero] at hcoef
    rw [Finset.sum_congr rfl (fun d _ => if_congr
      ⟨fun h => exponent_inj n j N h, fun h => h ▸ rfl⟩ rfl rfl),
      Finset.sum_ite_eq' p.support d₀ (fun d => p.coeff d), ite_eq_left hd₀] at hcoef
    simpa only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using hcoef
  · simpa only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using
      (MvPolynomial.notMem_support_iff.mp hd₀)

def awayChartEquiv :
    MvPolynomial {k // k ≠ j} S ≃ₐ[S] Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S) (MvPolynomial.X j) :=
  AlgEquiv.ofBijective
    (MvPolynomial.aeval fun k : {k // k ≠ j} => ratio S n j k.1)
    ⟨aeval_ratio_injective n j, by
      rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_range_ratio S n j,
        Algebra.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      rcases eq_or_ne k j with rfl | hk
      · exact ratio_self S n k ▸ one_mem _
      · exact ⟨MvPolynomial.X ⟨k, hk⟩, MvPolynomial.aeval_X _ _⟩⟩

theorem awayChartEquiv_X (k : {k // k ≠ j}) :
    (awayChartEquiv (S := S) n j) (MvPolynomial.X k)
      = ratio S n j k.1 :=
  MvPolynomial.aeval_X _ _

end AwayChart

section AwayBC

variable (j : Fin (n + 1))

local instance algebra_away_R :
    Algebra R (Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X j)) :=
  ((algebraMap A (Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X j))).comp (algebraMap R A)).toAlgebra

def awayMapXₐ :
    Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j) →ₐ[R] Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X j) where
  toRingHom := awayMapX R A n j
  commutes' r := RingHom.congr_fun (awayMapX_algebraMap R A n j) r

def incAₐ : A →ₐ[R] Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X j) where
  toRingHom := algebraMap A (Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X j))
  commutes' _ := rfl

def scalarRTensorAlgEquiv' (σ : Type*) : MvPolynomial σ R ⊗[R] A ≃ₐ[R] MvPolynomial σ A :=
  (Algebra.TensorProduct.comm R (MvPolynomial σ R) A).trans
    ((MvPolynomial.algebraTensorAlgEquiv R A).restrictScalars R)

theorem scalarRTensor_tmul_one {σ : Type*}
    (p : MvPolynomial σ R) :
    scalarRTensorAlgEquiv' R A σ (p ⊗ₜ (1 : A))
      = MvPolynomial.map (algebraMap R A) p := by
  simp only [scalarRTensorAlgEquiv', AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
    Algebra.TensorProduct.comm_tmul, MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]

theorem scalarRTensor_one_tmul {σ : Type*} (a : A) :
    scalarRTensorAlgEquiv' R A σ ((1 : MvPolynomial σ R) ⊗ₜ a)
      = MvPolynomial.C a := by
  simp only [scalarRTensorAlgEquiv', AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
    Algebra.TensorProduct.comm_tmul, MvPolynomial.algebraTensorAlgEquiv_tmul, map_one,
    MvPolynomial.smul_eq_C_mul, mul_one]

theorem awayMapX_chart_compat :
    (awayMapXₐ R A n j).comp
        (awayChartEquiv (S := R) n j).toAlgHom
      = AlgHom.comp
          ({ toRingHom := (awayChartEquiv (S := A) n j).toRingEquiv.toRingHom
             commutes' := fun r => by
               exact (awayChartEquiv (S := A) n j).commutes (algebraMap R A r) }
            : MvPolynomial {k // k ≠ j} A →ₐ[R] Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X j))
          (MvPolynomial.mapAlgHom (Algebra.ofId R A)) := by
  refine MvPolynomial.algHom_ext fun k => ?_
  simp only [AlgHom.comp_apply, MvPolynomial.mapAlgHom_apply,
    MvPolynomial.map_X, awayMapXₐ, AlgHom.coe_mk]
  erw [awayChartEquiv_X (S := R) n j k]
  rw [awayMapX_ratio]
  exact (awayChartEquiv_X (S := A) n j k).symm

def awayMvPolyBaseChangeEquiv :
    (Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j)) ⊗[R] A ≃+* Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X j) := by
  classical
  refine RingEquiv.ofBijective
    (Algebra.TensorProduct.productMap (awayMapXₐ R A n j)
      (incAₐ R A n j)).toRingHom ?_
  rw [show ((Algebra.TensorProduct.productMap _ _ : _ →ₐ[R] _).toRingHom : _ → _)
    = (Algebra.TensorProduct.productMap (awayMapXₐ R A n j)
        (incAₐ R A n j) : _ → _) from rfl]
  have hcongr : Function.Bijective
      (Algebra.TensorProduct.congr
        (awayChartEquiv (S := R) n j) (AlgEquiv.refl (A₁ := A))
        : MvPolynomial {k // k ≠ j} R ⊗[R] A → Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X j) ⊗[R] A) :=
    (Algebra.TensorProduct.congr _ _).bijective
  rw [← Function.Bijective.of_comp_iff
    (Algebra.TensorProduct.productMap (awayMapXₐ R A n j)
      (incAₐ R A n j) : _ → _) hcongr]
  have hcomp : (Algebra.TensorProduct.productMap (awayMapXₐ R A n j)
          (incAₐ R A n j)).comp
        (Algebra.TensorProduct.congr
          (awayChartEquiv (S := R) n j) AlgEquiv.refl).toAlgHom
      = AlgHom.comp
          ({ toRingHom := (awayChartEquiv (S := A) n j).toRingEquiv.toRingHom
             commutes' := fun r => by
               exact (awayChartEquiv (S := A) n j).commutes (algebraMap R A r) }
            : MvPolynomial {k // k ≠ j} A →ₐ[R] Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X j))
          (scalarRTensorAlgEquiv' R A {k // k ≠ j}).toAlgHom := by
    refine DFunLike.ext _ _ fun z => ?_
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul q a =>
      have hL := DFunLike.congr_fun (awayMapX_chart_compat R A n j) q
      simp only [AlgHom.comp_apply, MvPolynomial.mapAlgHom_apply] at hL
      have hcongr_tmul :
          (Algebra.TensorProduct.congr
              (awayChartEquiv (S := R) n j) (AlgEquiv.refl (A₁ := A)))
            (q ⊗ₜ a)
          = (awayChartEquiv (S := R) n j q) ⊗ₜ[R] a := by
        rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]; rfl
      have hstr_split :
          scalarRTensorAlgEquiv' R A {k // k ≠ j} (q ⊗ₜ a)
          = MvPolynomial.map (algebraMap R A) q * C a := by
        have hsplit : (q ⊗ₜ[R] a : MvPolynomial {k // k ≠ j} R ⊗[R] A)
            = (q ⊗ₜ (1 : A)) * ((1 : MvPolynomial {k // k ≠ j} R) ⊗ₜ a) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [hsplit, map_mul, scalarRTensor_tmul_one,
          scalarRTensor_one_tmul]
      simp only [AlgHom.coe_comp, Function.comp_apply]
      erw [hcongr_tmul]
      rw [Algebra.TensorProduct.productMap_apply_tmul]
      erw [hstr_split, map_mul, ← hL]
      congr 1
      exact ((awayChartEquiv (S := A) n j).commutes a).symm
  rw [show (Algebra.TensorProduct.productMap _ _ : _ → _) ∘
        (Algebra.TensorProduct.congr
          (awayChartEquiv (S := R) n j) AlgEquiv.refl : _ → _)
      = ((Algebra.TensorProduct.productMap (awayMapXₐ R A n j)
            (incAₐ R A n j)).comp
          (Algebra.TensorProduct.congr
            (awayChartEquiv (S := R) n j) AlgEquiv.refl).toAlgHom : _ → _) from rfl,
    hcomp]
  exact (awayChartEquiv (S := A) n j).bijective.comp
    (scalarRTensorAlgEquiv' R A {k // k ≠ j}).bijective

theorem awayMvPolyBaseChangeEquiv_tmul_one (x : Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j)) :
    awayMvPolyBaseChangeEquiv R A n j (x ⊗ₜ 1)
      = awayMapX R A n j x := by
  simp [awayMvPolyBaseChangeEquiv, RingEquiv.ofBijective,
    Algebra.TensorProduct.productMap_apply_tmul, awayMapXₐ]

theorem awayMvPolyBaseChangeEquiv_one_tmul (a : A) :
    awayMvPolyBaseChangeEquiv R A n j (1 ⊗ₜ a)
      = algebraMap A (Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X j)) a := by
  simp [awayMvPolyBaseChangeEquiv, RingEquiv.ofBijective,
    Algebra.TensorProduct.productMap_apply_tmul, incAₐ]

end AwayBC

theorem awayMap_fromZero_compat (s : MvPolynomial (Fin (n + 1)) R) :
    (Away.map (mvMapGraded R A n) s).comp
        ((HomogeneousLocalization.fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) _).comp
          (grad0Equiv R n).toRingHom)
      = ((HomogeneousLocalization.fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) _).comp
          (grad0Equiv A n).toRingHom).comp (algebraMap R A) := by
  ext r
  change (Localization.mk _ _ : Localization.Away ((mvMapGraded R A n) s))
    = Localization.mk _ _
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  simp [grad0Equiv, mvMapGraded, MvPolynomial.map_C]

theorem w_chart {d : ℕ} (hd : 0 < d)
    (s : MvPolynomial (Fin (n + 1)) R) (hs : s ∈ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d) :
    Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) ((mvMapGraded R A n) s)
        ((mvMapGraded R A n).map_mem hs) hd
      ≫ (Proj.map (mvMapGraded R A n)
          (irrelevant_le_map_mvMapGraded R A n)) ≫ π R n
    = Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) ((mvMapGraded R A n) s)
        ((mvMapGraded R A n).map_mem hs) hd
      ≫ π A n ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
  rw [← Category.assoc, Proj.awayι_comp_map (mvMapGraded R A n)
      (irrelevant_le_map_mvMapGraded R A n) hd s hs,
    π, π]
  simp only [Category.assoc]
  rw [← Category.assoc (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) s hs hd), Proj.awayι_toSpecZero,
    ← Category.assoc (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) _ _ hd), Proj.awayι_toSpecZero]
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (Spec.map <| CommRingCat.ofHom ·)
    (awayMap_fromZero_compat R A n s)

theorem w :
    (Proj.map (mvMapGraded R A n)
        (irrelevant_le_map_mvMapGraded R A n)) ≫ π R n
      = π A n ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
  refine (Proj.mapAffineOpenCover (mvMapGraded R A n)
    (irrelevant_le_map_mvMapGraded R A n)).openCover.hom_ext _ _ fun i => ?_
  obtain ⟨⟨d, hd⟩, s, hs⟩ := i
  exact w_chart R A n hd s hs

def chartIso (j : Fin (n + 1)) :
    (Scheme.Pullback.openCoverOfLeft (affineOpenCover R n).openCover
        (π R n) (Spec.map (CommRingCat.ofHom (algebraMap R A)))).X j
      ≅ Spec (.of (Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X j))) :=
  pullback.congrHom (awayι_comp_π R n j) rfl
    ≪≫ pullbackSpecIso R (Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j)) A
    ≪≫ (Scheme.Spec.mapIso
        (awayMvPolyBaseChangeEquiv R A n j).toCommRingCatIso.op).symm

theorem projMap_preimage_basicOpen_X (j : Fin (n + 1)) :
    Proj.map (mvMapGraded R A n) (irrelevant_le_map_mvMapGraded R A n)
        ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen _ (X j : MvPolynomial (Fin (n + 1)) R)
      = AlgebraicGeometry.Proj.basicOpen _ (X j : MvPolynomial (Fin (n + 1)) A) := by
  rw [AlgebraicGeometry.Proj.map_preimage_basicOpen]
  exact congrArg (AlgebraicGeometry.Proj.basicOpen _) (MvPolynomial.map_X _ j)

theorem map_preimage_basicOpen_X' (j : Fin (n + 1)) :
    map R A n ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen _ (X j : MvPolynomial (Fin (n + 1)) R)
      = AlgebraicGeometry.Proj.basicOpen _ (X j : MvPolynomial (Fin (n + 1)) A) :=
  projMap_preimage_basicOpen_X R A n j

theorem isPullback_map' :
    IsPullback (map R A n) (π A n) (π R n)
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
  rw [map_eq]
  set gmap := Spec.map (CommRingCat.ofHom (algebraMap R A))
  set c := pullback.lift
    (Proj.map (mvMapGraded R A n) (irrelevant_le_map_mvMapGraded R A n))
    (π A n) (w R A n) with hc
  have hkey : ∀ j : Fin (n + 1),
      Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X j) (X_mem_one A n j) one_pos ≫ c
      = (chartIso R A n j).inv
        ≫ (Scheme.Pullback.openCoverOfLeft (affineOpenCover R n).openCover
            (π R n) gmap).f j := by
    intro j
    have haux : ∀ {y : MvPolynomial (Fin (n + 1)) A}
        (h : (mvMapGraded R A n) (X j) = y) (hy : y ∈ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) 1),
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) y hy one_pos
            ≫ Proj.map (mvMapGraded R A n) (irrelevant_le_map_mvMapGraded R A n)
          = Spec.map (CommRingCat.ofHom
              (h ▸ HomogeneousLocalization.Away.map (mvMapGraded R A n) (X j)))
            ≫ Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X j) (X_mem_one R n j) one_pos := by
      intro y h hy; subst h
      exact Proj.awayι_comp_map (mvMapGraded R A n)
        (irrelevant_le_map_mvMapGraded R A n) one_pos (X j)
        (X_mem_one R n j)
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hc, pullback.lift_fst,
        haux (mvMapGraded_X R A n j) (X_mem_one A n j)]
      erw [chartIso, Iso.trans_inv, Iso.trans_inv, Iso.symm_inv,
        Functor.mapIso_hom, Iso.op_hom, Scheme.Pullback.openCoverOfLeft_f,
        pullback.congrHom_inv]
      erw [Category.assoc, Category.assoc, Category.assoc]
      erw [pullback.lift_fst, pullback.lift_fst_assoc]
      simp only [Category.comp_id, affineOpenCover_f]
      rw [pullbackSpecIso_inv_fst_assoc,
        show Scheme.Spec.map
            (awayMvPolyBaseChangeEquiv R A n j).toCommRingCatIso.hom.op
          = Spec.map (CommRingCat.ofHom
              (awayMvPolyBaseChangeEquiv R A n j).toRingHom) from rfl,
        ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (· ≫ Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X j) (X_mem_one R n j) one_pos)
        (congrArg (Spec.map <| CommRingCat.ofHom ·)
          (RingHom.ext fun x =>
            (awayMvPolyBaseChangeEquiv_tmul_one R A n j x).symm))
    · rw [Category.assoc, hc, pullback.lift_snd, awayι_comp_π A n j]
      erw [chartIso, Iso.trans_inv, Iso.trans_inv, Iso.symm_inv,
        Functor.mapIso_hom, Iso.op_hom, Scheme.Pullback.openCoverOfLeft_f,
        pullback.congrHom_inv]
      erw [Category.assoc, Category.assoc, Category.assoc]
      erw [pullback.lift_snd, pullback.lift_snd_assoc]
      simp only [Category.comp_id]
      rw [pullbackSpecIso_inv_snd,
        show Scheme.Spec.map
            (awayMvPolyBaseChangeEquiv R A n j).toCommRingCatIso.hom.op
          = Spec.map (CommRingCat.ofHom
              (awayMvPolyBaseChangeEquiv R A n j).toRingHom) from rfl,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (Spec.map <| CommRingCat.ofHom ·)
        (RingHom.ext fun a =>
          (awayMvPolyBaseChangeEquiv_one_tmul R A n j a).symm)
  have : IsIso c := by
    set 𝒰 := Scheme.Pullback.openCoverOfLeft (affineOpenCover R n).openCover
      (π R n) gmap
    refine IsZariskiLocalAtTarget.of_openCover (P := MorphismProperty.isomorphisms Scheme)
      𝒰 fun (j : Fin (n + 1)) => ?_
    have hbase : IsOpenImmersion ((affineOpenCover R n).openCover.f j) :=
      inferInstanceAs (IsOpenImmersion ((affineOpenCover R n).openCover.f
        (show (affineOpenCover R n).openCover.I₀ from j)))
    have hcover : IsOpenImmersion (𝒰.f j) :=
      inferInstanceAs (IsOpenImmersion (𝒰.f (show 𝒰.I₀ from j)))
    rw [MorphismProperty.isomorphisms.iff]
    change IsIso (pullback.snd c (𝒰.f j))
    have hrange : Set.range
          (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X j) (X_mem_one A n j) one_pos).base
        = Set.range (pullback.fst c (𝒰.f j)).base := by
      have h𝒰f : (𝒰.f j).opensRange
          = pullback.fst (π R n) gmap ⁻¹ᵁ
              ((affineOpenCover R n).openCover.f j).opensRange := by
        refine TopologicalSpace.Opens.ext ?_
        have := Scheme.Pullback.range_map
          ((affineOpenCover R n).openCover.f j ≫ π R n) gmap
          (π R n) gmap
          ((affineOpenCover R n).openCover.f j)
          (𝟙 _) (𝟙 _) (by rw [Category.comp_id])
          (by rw [Category.comp_id, Category.id_comp])
        refine this.trans ?_
        rw [show Set.range (𝟙 (Spec (.of A)) : Spec (.of A) ⟶ Spec (.of A)) =
          Set.univ from Set.range_id,
          Set.preimage_univ, Set.inter_univ]
        exact (Scheme.Hom.coe_preimage (f := pullback.fst (π R n) gmap)
          (U := ((affineOpenCover R n).openCover.f j).opensRange)).symm
      have key : (pullback.fst c (𝒰.f j)).opensRange
          = (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X j) (X_mem_one A n j) one_pos).opensRange := by
        rw [Scheme.Hom.opensRange_pullbackFst (𝒰.f j) c, h𝒰f,
          ← Scheme.Hom.comp_preimage, hc, pullback.lift_fst,
          show ((affineOpenCover R n).openCover.f j).opensRange
            = AlgebraicGeometry.Proj.basicOpen _ (X j) from
            Proj.opensRange_awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X j) (X_mem_one R n j) one_pos,
          projMap_preimage_basicOpen_X R A n j,
          Proj.opensRange_awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X j) (X_mem_one A n j) one_pos]
      exact (congrArg SetLike.coe key).symm
    let e := IsOpenImmersion.isoOfRangeEq
      (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X j) (X_mem_one A n j) one_pos)
      (pullback.fst c (𝒰.f j)) hrange
    have hsnd : e.hom ≫ pullback.snd c (𝒰.f j) = (chartIso R A n j).inv := by
      rw [show e.hom = pullback.lift _ (chartIso R A n j).inv (hkey j) from
        (cancel_mono (pullback.fst _ _)).mp
          ((IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _).trans (pullback.lift_fst _ _ _).symm)]
      exact pullback.lift_snd _ _ _
    have : IsIso (e.hom ≫ pullback.snd c (𝒰.f j)) := hsnd ▸ inferInstance
    exact IsIso.of_isIso_comp_left e.hom (pullback.snd c (𝒰.f j))
  exact IsPullback.of_iso_pullback ⟨w R A n⟩ (asIso c)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

end ProjBaseChange

end AlgebraicGeometry.ProjSpace

end
end AlgebraicCurves.Geometry.Projective.Proofs.ProjSpace_isPullback_map
end ProofImplementation

universe u
open AlgebraicCurves.Geometry.Projective.Proofs.ProjSpace_isPullback_map CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial HomogeneousLocalization TensorProduct in
theorem AlgebraicGeometry.ProjSpace.isPullback_map (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] (n : ℕ) :
    IsPullback (AlgebraicGeometry.ProjSpace.map R A n) (AlgebraicGeometry.ProjSpace.π A n)
        (AlgebraicGeometry.ProjSpace.π R n)
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
  AlgebraicGeometry.ProjSpace.isPullback_map' R A n

end Src_DotTwoNeronPort262

section Src_DotTwoNeronPort301

section

namespace AbelianVarieties
namespace NOSProofs
namespace DilatationSurjections
universe u

namespace DilatationQuotient

open AffineDilatation

variable {R : Type u} [CommRing R] (π : R)
  {C : Type u} (A : Type u) [CommRing C] [CommRing A] [Algebra R C] [Algebra R A] [Algebra C A]
      [IsScalarTower R C A]


theorem q_a : (algebraMap C A) (algebraMap R C π) = (algebraMap R A π) := (IsScalarTower.algebraMap_apply R C A π).symm

noncomputable def Φ : (Localization.Away (algebraMap R C π)) →ₐ[C] (Localization.Away (algebraMap R A π)) :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (algebraMap R C π)) (f := Algebra.ofId C (Localization.Away (algebraMap R A π))) (fun y => by
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp y.2
    change IsUnit (algebraMap C (Localization.Away (algebraMap R A π)) y)
    rw [← hn, map_pow, IsScalarTower.algebraMap_apply C A (Localization.Away (algebraMap R A π)), q_a π A]
    exact IsUnit.pow n (IsLocalization.Away.algebraMap_isUnit (S := (Localization.Away (algebraMap R A π))) (algebraMap R A π)))

theorem Φ_algebraMap (c : C) : Φ π A (algebraMap C (Localization.Away (algebraMap R C π)) c) = algebraMap A (Localization.Away (algebraMap R A π)) ((algebraMap C A) c) := by
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply C A (Localization.Away (algebraMap R A π))]

theorem Φ_mk' (c : C) (n : ℕ) :
    Φ π A (IsLocalization.mk' (Localization.Away (algebraMap R C π)) c (⟨(algebraMap R C π) ^ n, pow_mem (Submonoid.mem_powers _) n⟩ : Submonoid.powers
        (algebraMap R C π))) =
      IsLocalization.mk' (Localization.Away (algebraMap R A π)) ((algebraMap C A) c) (⟨(algebraMap R A π) ^ n, pow_mem (Submonoid.mem_powers _) n⟩ : Submonoid.powers
          (algebraMap R A π)) := by
  rw [IsLocalization.eq_mk'_iff_mul_eq]
  have h : IsLocalization.mk' (Localization.Away (algebraMap R C π)) c (⟨(algebraMap R C π) ^ n, pow_mem (Submonoid.mem_powers _) n⟩ : Submonoid.powers
      (algebraMap R C π)) * algebraMap C (Localization.Away (algebraMap R C π)) ((algebraMap R C π) ^ n) =
      algebraMap C (Localization.Away (algebraMap R C π)) c := IsLocalization.mk'_spec (Localization.Away (algebraMap R C π)) c ⟨(algebraMap R C π) ^ n, pow_mem (Submonoid.mem_powers _) n⟩
  have h2 := congrArg (Φ π A) h
  rw [map_mul, Φ_algebraMap, Φ_algebraMap, map_pow, q_a π A] at h2
  rw [← h2]

theorem Φ_mem_subalgebra (J : Ideal C) (x : (Localization.Away (algebraMap R C π))) (hx : x ∈ subalgebra J (algebraMap R C π)) :
    Φ π A x ∈ subalgebra (J.map (algebraMap C A)) (algebraMap R A π) := by
  have hle : (subalgebra J (algebraMap R C π)).map (Φ π A) ≤ (subalgebra (J.map (algebraMap C A)) (algebraMap R A π)).restrictScalars C := by
    rw [subalgebra_eq_adjoin, AlgHom.map_adjoin]
    apply Algebra.adjoin_le
    rintro _ ⟨y, ⟨g, hg, rfl⟩, rfl⟩
    change Φ π A _ ∈ subalgebra (J.map (algebraMap C A)) (algebraMap R A π)
    have : Φ π A (IsLocalization.mk' (Localization.Away (algebraMap R C π)) g (⟨(algebraMap R C π), Submonoid.mem_powers (algebraMap R C π)⟩ : Submonoid.powers (algebraMap R C π))) =
        IsLocalization.mk' (Localization.Away (algebraMap R A π)) ((algebraMap C A) g) (⟨(algebraMap R A π), Submonoid.mem_powers (algebraMap R A π)⟩ : Submonoid.powers (algebraMap R A π)) := by
      have h := Φ_mk' π A g 1
      simp only [pow_one] at h
      exact h
    rw [this]
    exact gen_subset _ _ ⟨(algebraMap C A) g, Ideal.mem_map_of_mem _ hg, rfl⟩
  exact hle ⟨x, hx, rfl⟩

noncomputable def θ (J : Ideal C) :
    AffineDilatation.Ring J (algebraMap R C π) →ₐ[C] AffineDilatation.Ring (J.map (algebraMap C A)) (algebraMap R A π) where
  toFun x := ⟨Φ π A x.1, Φ_mem_subalgebra π A J x.1 x.2⟩
  map_one' := Subtype.ext (by change Φ π A 1 = 1; exact map_one _)
  map_mul' x y := Subtype.ext (by
    change Φ π A (x.1 * y.1) = Φ π A x.1 * Φ π A y.1
    exact map_mul _ _ _)
  map_zero' := Subtype.ext (by change Φ π A 0 = 0; exact map_zero _)
  map_add' x y := Subtype.ext (by
    change Φ π A (x.1 + y.1) = Φ π A x.1 + Φ π A y.1
    exact map_add _ _ _)
  commutes' c := Subtype.ext (by
    change Φ π A (algebraMap C (Localization.Away (algebraMap R C π)) c) = algebraMap C (Localization.Away (algebraMap R A π)) c
    exact AlgHom.commutes _ _)

theorem coe_θ (J : Ideal C) (x : AffineDilatation.Ring J (algebraMap R C π)) : ((θ π A J x : AffineDilatation.Ring
    (J.map (algebraMap C A)) (algebraMap R A π)) : (Localization.Away (algebraMap R A π))) = Φ π A x.1 := rfl

theorem θ_surjective (J : Ideal C) (hsurj : Function.Surjective (algebraMap C A)) : Function.Surjective (θ π A J)
    := by
  intro y
  suffices h : ∀ z : (Localization.Away (algebraMap R A π)), z ∈ subalgebra (J.map (algebraMap C A)) (algebraMap R A π) → ∃ x : AffineDilatation.Ring J (algebraMap R C π), Φ π A x.1 =
      z by
    obtain ⟨x, hx⟩ := h y.1 y.2
    exact ⟨x, Subtype.ext hx⟩
  intro z hz
  rw [subalgebra_eq_adjoin] at hz
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨h, hh, rfl⟩ := hz
    obtain ⟨g, hg, rfl⟩ := (Ideal.mem_map_iff_of_surjective (algebraMap C A) hsurj).mp hh
    refine ⟨divElem J (algebraMap R C π) g hg, ?_⟩
    have h := Φ_mk' π A g 1
    simp only [pow_one] at h
    exact h
  | algebraMap r =>
    obtain ⟨c, rfl⟩ := hsurj r
    exact ⟨algebraMap C _ c, Φ_algebraMap π A c⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx'⟩ := hx; obtain ⟨y', hy'⟩ := hy
    exact ⟨x' + y', by rw [← hx', ← hy']; exact map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', hx'⟩ := hx; obtain ⟨y', hy'⟩ := hy
    exact ⟨x' * y', by rw [← hx', ← hy']; exact map_mul _ _ _⟩

theorem θ_eq_zero_iff (J : Ideal C) (x : AffineDilatation.Ring J (algebraMap R C π)) :
    θ π A J x = 0 ↔ ∃ ν : ℕ, (algebraMap R _ π) ^ ν * x ∈
      (RingHom.ker (algebraMap C A)).map (algebraMap C (AffineDilatation.Ring J (algebraMap R C π))) := by
  constructor
  · intro h0
    have h0' : Φ π A x.1 = 0 := by
      have := congrArg Subtype.val h0
      exact this
    obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.mk'_surjective (Submonoid.powers (algebraMap R C π)) x.1
    obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
    have hs : s = ⟨(algebraMap R C π) ^ m, pow_mem (Submonoid.mem_powers _) m⟩ := Subtype.ext hm.symm
    subst hs
    simp only at hcs
    rw [← hcs, Φ_mk', IsLocalization.mk'_eq_zero_iff] at h0'
    obtain ⟨⟨t, ht⟩, hct⟩ := h0'
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp ht
    have hker : (algebraMap R C π) ^ k * c ∈ RingHom.ker (algebraMap C A) := by
      rw [RingHom.mem_ker, map_mul, map_pow, q_a π A, hk]
      exact hct
    refine ⟨m + k, ?_⟩
    have heq : (algebraMap R (AffineDilatation.Ring J (algebraMap R C π)) π) ^ (m + k) * x =
        algebraMap C (AffineDilatation.Ring J (algebraMap R C π)) ((algebraMap R C π) ^ k * c) := by
      apply Subtype.ext
      change (algebraMap R (Localization.Away (algebraMap R C π)) π) ^ (m + k) * x.1 = algebraMap C (Localization.Away (algebraMap R C π)) ((algebraMap R C π) ^ k * c)
      have hspec : algebraMap C (Localization.Away (algebraMap R C π)) ((algebraMap R C π) ^ m) *
          IsLocalization.mk' (Localization.Away (algebraMap R C π)) c (⟨(algebraMap R C π) ^ m, pow_mem (Submonoid.mem_powers _) m⟩ : Submonoid.powers
              (algebraMap R C π)) =
          algebraMap C (Localization.Away (algebraMap R C π)) c :=
        IsLocalization.mk'_spec' (Localization.Away (algebraMap R C π)) c ⟨(algebraMap R C π) ^ m, pow_mem (Submonoid.mem_powers _) m⟩
      rw [IsScalarTower.algebraMap_apply R C (Localization.Away (algebraMap R C π)), ← map_pow, add_comm, pow_add, map_mul, mul_assoc,
          ← hcs, hspec,
        ← map_mul]
    rw [heq]
    exact Ideal.mem_map_of_mem _ hker
  · rintro ⟨ν, hν⟩
    have hkill : ∀ y ∈ (RingHom.ker (algebraMap C A)).map (algebraMap C (AffineDilatation.Ring J (algebraMap R C π))), θ π A J y =
        0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, hi, rfl⟩ := hy
        rw [AlgHom.commutes]
        apply Subtype.ext
        change algebraMap C (Localization.Away (algebraMap R A π)) i = 0
        rw [IsScalarTower.algebraMap_apply C A (Localization.Away (algebraMap R A π)), RingHom.mem_ker.mp hi, map_zero]
      | zero => exact map_zero _
      | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
      | smul c y _ hy => rw [smul_eq_mul, map_mul, hy, mul_zero]
    have h := hkill _ hν
    rw [map_mul, map_pow] at h
    have hunit : IsUnit ((θ π A J) (algebraMap R (AffineDilatation.Ring J (algebraMap R C π)) π) :
        AffineDilatation.Ring (J.map (algebraMap C A)) (algebraMap R A π)).1 := by
      rw [coe_θ]
      change IsUnit (Φ π A (algebraMap R (Localization.Away (algebraMap R C π)) π))
      rw [IsScalarTower.algebraMap_apply R C (Localization.Away (algebraMap R C π)), Φ_algebraMap, q_a π A]
      exact IsLocalization.Away.algebraMap_isUnit (S := (Localization.Away (algebraMap R A π))) (algebraMap R A π)
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    change (((θ π A J) (algebraMap R _ π)).1) ^ ν * (θ π A J x).1 = 0 at h'
    exact (hunit.pow ν).mul_right_eq_zero.mp h'

theorem main (hsurj : Function.Surjective (algebraMap C A)) (J : Ideal C) :
    ∃ θ' : AffineDilatation.Ring J (algebraMap R C π) →ₐ[C] AffineDilatation.Ring (J.map (algebraMap C A)) (algebraMap R A π),
      Function.Surjective θ' ∧
      ∀ x : AffineDilatation.Ring J (algebraMap R C π),
        θ' x = 0 ↔ ∃ ν : ℕ, (algebraMap R _ π) ^ ν * x ∈
          (RingHom.ker (algebraMap C A)).map (algebraMap C (AffineDilatation.Ring J (algebraMap R C π))) :=
  ⟨θ π A J, θ_surjective π A J hsurj, θ_eq_zero_iff π A J⟩

end DilatationQuotient

end DilatationSurjections
end NOSProofs
end AbelianVarieties
end

section
universe u
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.DilatationSurjections in
theorem AffineDilatation.exists_algHom_surjective_ker_iff_of_surjective
    {R : Type u} [CommRing R] (π : R)
    {C A : Type u} [CommRing C] [CommRing A] [Algebra R C] [Algebra R A] [Algebra C A]
        [IsScalarTower R C A]
    (hsurj : Function.Surjective (algebraMap C A)) (J : Ideal C) :
    ∃ θ' : AffineDilatation.Ring J (algebraMap R C π) →ₐ[C]
        AffineDilatation.Ring (J.map (algebraMap C A)) (algebraMap R A π),
      Function.Surjective θ' ∧
      ∀ x : AffineDilatation.Ring J (algebraMap R C π),
        θ' x = 0 ↔ ∃ ν : ℕ, (algebraMap R _ π) ^ ν * x ∈
          (RingHom.ker (algebraMap C A)).map (algebraMap C (AffineDilatation.Ring J (algebraMap R C
              π))) :=
  DilatationQuotient.main π A hsurj J

end


section

open AffineDilatation
namespace AbelianVarieties
namespace NOSProofs
namespace DilatationUniversal
universe u v

namespace AffineDilatation
namespace UniversalProperty

open scoped nonZeroDivisors

variable {A : Type u} [CommRing A]
variable {C : Type v} [CommRing C] [Algebra A C]

theorem algHom_ext (I : Ideal A) (a : A) (hreg : IsSMulRegular C a)
    (φ ψ : Ring I a →ₐ[A] C) : φ = ψ := by
  apply AlgHom.ext
  rintro ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      change φ (divElem I a g hg) = ψ (divElem I a g hg)
      have h := congrArg φ (algebraMap_mul_divElem I a g hg)
      have h' := congrArg ψ (algebraMap_mul_divElem I a g hg)
      rw [map_mul, φ.commutes, φ.commutes] at h
      rw [map_mul, ψ.commutes, ψ.commutes] at h'
      refine hreg (?_ : a • φ (divElem I a g hg) = a • ψ (divElem I a g hg))
      rw [Algebra.smul_def, Algebra.smul_def, h, h']
  | algebraMap r =>
      exact (φ.commutes r).trans (ψ.commutes r).symm
  | add x y hx hy ihx ihy =>
      have : (⟨x + y, Subalgebra.add_mem _ hx hy⟩ : Ring I a) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
      have : (⟨x * y, Subalgebra.mul_mem _ hx hy⟩ : Ring I a) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [this, map_mul, map_mul, ihx, ihy]

theorem subsingleton_algHom (I : Ideal A) (a : A) (hreg : IsSMulRegular C a) :
    Subsingleton (Ring I a →ₐ[A] C) :=
  ⟨algHom_ext I a hreg⟩

theorem nonempty_algHom (I : Ideal A) (a : A) (hreg : IsSMulRegular C a)
    (hI : I.map (algebraMap A C) ≤ Ideal.span {algebraMap A C a}) :
    Nonempty (Ring I a →ₐ[A] C) := by
  classical
  set b : C := algebraMap A C a with hb
  let Ca := Localization.Away b
  let j : C →+* Ca := algebraMap C Ca
  have hj : Function.Injective j := by
    refine IsLocalization.injective Ca (M := Submonoid.powers b) ?_
    rw [Submonoid.powers_le]
    rw [mem_nonZeroDivisors_iff_right]
    intro c hc
    refine hreg (?_ : a • c = a • (0 : C))
    rw [Algebra.smul_def, Algebra.smul_def, mul_zero, mul_comm]
    exact hc
  have hunit : IsUnit ((j.comp (algebraMap A C)) a) := by
    change IsUnit (j b)
    exact IsLocalization.Away.algebraMap_isUnit b
  let Φ : Localization.Away a →+* Ca := IsLocalization.Away.lift a hunit
  have hΦalg : ∀ g : A, Φ (algebraMap A (Localization.Away a) g) = j (algebraMap A C g) := by
    intro g
    exact IsLocalization.Away.lift_eq a hunit g
  have hΦmk : ∀ g : A, Φ (IsLocalization.mk' (Localization.Away a) g
      (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a)) * j b = j (algebraMap A C g) := by
    intro g
    have h := IsLocalization.mk'_spec (Localization.Away a) g
      (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a)
    have h' := congrArg Φ h
    rw [map_mul, hΦalg, hΦalg] at h'
    exact h'
  have hrange : ∀ x ∈ subalgebra I a, Φ x ∈ j.range := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
        obtain ⟨g, hg, rfl⟩ := hx
        have hgC : algebraMap A C g ∈ Ideal.span {b} := hI (Ideal.mem_map_of_mem _ hg)
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hgC
        refine ⟨c, ?_⟩
        have h1 := hΦmk g
        rw [← hc, map_mul] at h1
        exact ((IsLocalization.Away.algebraMap_isUnit b).mul_left_injective h1).symm
    | algebraMap r => exact ⟨algebraMap A C r, (hΦalg r).symm⟩
    | add x y _ _ ihx ihy => rw [map_add]; exact Subring.add_mem _ ihx ihy
    | mul x y _ _ ihx ihy => rw [map_mul]; exact Subring.mul_mem _ ihx ihy
  let e : C ≃+* j.range := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun x y h => hj (congrArg Subtype.val h), RingHom.rangeRestrict_surjective j⟩
  let ΦD : Ring I a →+* j.range :=
    (Φ.comp (subalgebra I a).val.toRingHom).codRestrict j.range (fun x => hrange x.1 x.2)
  let φ : Ring I a →+* C := e.symm.toRingHom.comp ΦD
  have hφ : ∀ x : Ring I a, j (φ x) = Φ x := by
    intro x
    have h1 : (e (φ x) : Ca) = (ΦD x : Ca) := by
      change (e (e.symm (ΦD x)) : Ca) = _
      rw [RingEquiv.apply_symm_apply]
    exact h1
  refine ⟨{ φ with commutes' := ?_ }⟩
  intro g
  apply hj
  change j (φ (algebraMap A (Ring I a) g)) = j (algebraMap A C g)
  rw [hφ]
  exact hΦalg g

end UniversalProperty
end AffineDilatation

end DilatationUniversal
end NOSProofs
end AbelianVarieties
end

section
universe u v
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.DilatationUniversal in
theorem AffineDilatation.nonempty_algHom_and_subsingleton_of_isSMulRegular
    {A : Type u} [CommRing A] (I : Ideal A) (a : A)
    {C : Type v} [CommRing C] [Algebra A C] (hreg : IsSMulRegular C a)
    (hI : I.map (algebraMap A C) ≤ Ideal.span {algebraMap A C a}) :
    Nonempty (AffineDilatation.Ring I a →ₐ[A] C) ∧
      Subsingleton (AffineDilatation.Ring I a →ₐ[A] C) :=
  ⟨AffineDilatation.UniversalProperty.nonempty_algHom I a hreg hI,
    AffineDilatation.UniversalProperty.subsingleton_algHom I a hreg⟩

end


section

open AffineDilatation
namespace AbelianVarieties
namespace NOSProofs
namespace DilatationLocalization
universe u v

namespace AffineDilatation
namespace LocalizationCompat


variable {A : Type u} [CommRing A] (I : Ideal A) (a : A)
variable (M : Submonoid A) (A' : Type v) [CommRing A'] [Algebra A A'] [IsLocalization M A']


omit [IsLocalization M A'] in
theorem mem_map (ha : a ∈ I) : (algebraMap A A' a) ∈ (Ideal.map (algebraMap A A') I) := Ideal.mem_map_of_mem _ ha

omit [IsLocalization M A'] in
theorem isSMulRegular_target (ha : a ∈ I) : IsSMulRegular (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a)) a := by
  have h := (AffineDilatation.isSMulRegular_and_map_eq_span_singleton (Ideal.map (algebraMap A A') I) (algebraMap A A' a) (mem_map I a A' ha)).1
  intro x y hxy
  apply h
  change (algebraMap A A' a) • x = (algebraMap A A' a) • y
  rw [algebraMap_smul, algebraMap_smul]
  exact hxy

omit [IsLocalization M A'] in
theorem algebraMap_eq_comp : algebraMap A (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a)) = (algebraMap A' (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a))).comp (algebraMap A A') :=
  IsScalarTower.algebraMap_eq A A' (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a))

omit [IsLocalization M A'] in
theorem map_le_span (ha : a ∈ I) :
    I.map (algebraMap A (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a))) ≤ Ideal.span {algebraMap A (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a)) a} := by
  have h := (AffineDilatation.isSMulRegular_and_map_eq_span_singleton (Ideal.map (algebraMap A A') I) (algebraMap A A' a) (mem_map I a A' ha)).2
  rw [algebraMap_eq_comp, ← Ideal.map_map, h]
  rfl

omit [IsLocalization M A'] in
theorem nonempty_algHom (ha : a ∈ I) : Nonempty ((AffineDilatation.Ring I a) →ₐ[A] (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a))) :=
  (AffineDilatation.nonempty_algHom_and_subsingleton_of_isSMulRegular I a
    (isSMulRegular_target I a A' ha) (map_le_span I a A' ha)).1

omit [IsLocalization M A'] in
theorem pow_smul_eq_of_coe_eq {B : Type v} [CommRing B] (J : Ideal B) (b : B) (n : ℕ) (g : B)
    (x : AffineDilatation.Ring J b)
    (hx : (x : Localization.Away b) =
      IsLocalization.mk' (Localization.Away b) g (⟨b ^ n, n, rfl⟩ : Submonoid.powers b)) :
    b ^ n • x = algebraMap B (AffineDilatation.Ring J b) g := by
  apply Subtype.ext
  change (b ^ n • x : AffineDilatation.Ring J b).1 = algebraMap B (Localization.Away b) g
  rw [Algebra.smul_def]
  change algebraMap B (Localization.Away b) (b ^ n) * (x : Localization.Away b) = _
  rw [hx, mul_comm]
  exact IsLocalization.mk'_spec (Localization.Away b) g (⟨b ^ n, n, rfl⟩ : Submonoid.powers b)

omit [IsLocalization M A'] in
theorem pow_smul_map_eq (φ : (AffineDilatation.Ring I a) →ₐ[A] (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a))) (n : ℕ) (g : A) (x : (AffineDilatation.Ring I a))
    (hx : (x : Localization.Away a) =
      IsLocalization.mk' (Localization.Away a) g (⟨a ^ n, n, rfl⟩ : Submonoid.powers a)) :
    a ^ n • φ x = algebraMap A (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a)) g := by
  rw [← map_smul, pow_smul_eq_of_coe_eq I a n g x hx, φ.commutes]

omit [IsLocalization M A'] in
theorem isSMulRegular_pow (ha : a ∈ I) (n : ℕ) : IsSMulRegular (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a)) (a ^ n) :=
  IsSMulRegular.pow n (isSMulRegular_target I a A' ha)

private theorem map_units (φ : (AffineDilatation.Ring I a) →ₐ[A] (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a))) (m : M) :
    IsUnit (φ (algebraMap A (AffineDilatation.Ring I a) (m : A))) := by
  rw [φ.commutes, algebraMap_eq_comp, RingHom.comp_apply]
  exact (IsLocalization.map_units A' m).map (algebraMap A' (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a)))

theorem surj (ha : a ∈ I) (φ : (AffineDilatation.Ring I a) →ₐ[A] (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a))) (y : (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a))) :
    ∃ (x : (AffineDilatation.Ring I a)) (m : M), y * φ (algebraMap A (AffineDilatation.Ring I a) (m : A)) = φ x := by
  obtain ⟨n, g', hg', hy⟩ :=
    (AffineDilatation.mem_subalgebra_iff_exists_mem_pow (Ideal.map (algebraMap A A') I) (algebraMap A A' a) (mem_map I a A' ha) y.1).1 y.2
  rw [← Ideal.map_pow] at hg'
  obtain ⟨⟨⟨g₀, hg₀⟩, m⟩, hgm⟩ := (IsLocalization.mem_map_algebraMap_iff M A').1 hg'
  simp only at hgm
  have hx₀ : IsLocalization.mk' (Localization.Away a) g₀ (⟨a ^ n, n, rfl⟩ : Submonoid.powers a) ∈
      AffineDilatation.subalgebra I a :=
    (AffineDilatation.mem_subalgebra_iff_exists_mem_pow I a ha _).2 ⟨n, g₀, hg₀, rfl⟩
  refine ⟨⟨_, hx₀⟩, m, ?_⟩
  apply isSMulRegular_pow I a A' ha n
  change a ^ n • (y * φ (algebraMap A (AffineDilatation.Ring I a) (m : A))) = a ^ n • φ ⟨_, hx₀⟩
  rw [pow_smul_map_eq I a A' φ n g₀ ⟨_, hx₀⟩ rfl, ← smul_mul_assoc]
  have hy' : a ^ n • y = algebraMap A' (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a)) g' := by
    rw [← algebraMap_smul A' (a ^ n) y, map_pow]
    exact pow_smul_eq_of_coe_eq (Ideal.map (algebraMap A A') I) (algebraMap A A' a) n g' y hy.symm
  rw [hy', φ.commutes, algebraMap_eq_comp, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, hgm]

theorem exists_of_eq (ha : a ∈ I) (φ : (AffineDilatation.Ring I a) →ₐ[A] (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a))) (x₁ x₂ : (AffineDilatation.Ring I a)) (h : φ x₁ = φ x₂) :
    ∃ c : Algebra.algebraMapSubmonoid (AffineDilatation.Ring I a) M, (c : (AffineDilatation.Ring I a)) * x₁ = (c : (AffineDilatation.Ring I a)) * x₂ := by
  obtain ⟨n₁, g₁, hg₁, hx₁⟩ := (AffineDilatation.mem_subalgebra_iff_exists_mem_pow I a ha x₁.1).1
      x₁.2
  obtain ⟨n₂, g₂, hg₂, hx₂⟩ := (AffineDilatation.mem_subalgebra_iff_exists_mem_pow I a ha x₂.1).1
      x₂.2
  have h₁ : a ^ (n₁ + n₂) • φ x₁ = algebraMap A (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a)) (a ^ n₂ * g₁) := by
    rw [pow_add, mul_comm, mul_smul, pow_smul_map_eq I a A' φ n₁ g₁ x₁ hx₁.symm, Algebra.smul_def,
      ← map_mul]
  have h₂ : a ^ (n₁ + n₂) • φ x₂ = algebraMap A (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a)) (a ^ n₁ * g₂) := by
    rw [pow_add, mul_smul, pow_smul_map_eq I a A' φ n₂ g₂ x₂ hx₂.symm, Algebra.smul_def, ← map_mul]
  have h12 : algebraMap A (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a)) (a ^ n₂ * g₁) = algebraMap A (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a)) (a ^ n₁ * g₂) := by
    rw [← h₁, ← h₂, h]
  have h12' : algebraMap A' (Localization.Away (algebraMap A A' a)) (algebraMap A A' (a ^ n₂ * g₁ - a ^ n₁ * g₂)) =
      0 := by
    have := congrArg (fun z : (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a)) => (z : Localization.Away (algebraMap A A' a))) h12
    change algebraMap A (Localization.Away (algebraMap A A' a)) (a ^ n₂ * g₁) =
      algebraMap A (Localization.Away (algebraMap A A' a)) (a ^ n₁ * g₂) at this
    rw [IsScalarTower.algebraMap_apply A A' (Localization.Away (algebraMap A A' a)),
      IsScalarTower.algebraMap_apply A A' (Localization.Away (algebraMap A A' a)) (a ^ n₁ * g₂)] at this
    rw [map_sub, map_sub, this, sub_self]
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap A A' a))
    (Localization.Away (algebraMap A A' a)) _).1 h12'
  have hk' : algebraMap A A' (a ^ k * (a ^ n₂ * g₁ - a ^ n₁ * g₂)) = 0 := by
    rw [map_mul, map_pow]; exact hk
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff M A' _).1 hk'
  refine ⟨⟨algebraMap A (AffineDilatation.Ring I a) (m : A), m, m.2, rfl⟩, ?_⟩
  apply Subtype.ext
  change algebraMap A (Localization.Away a) (m : A) * (x₁ : Localization.Away a) =
    algebraMap A (Localization.Away a) (m : A) * (x₂ : Localization.Away a)
  rw [← hx₁, ← hx₂, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mul_mk'_eq_mk'_of_mul,
    IsLocalization.eq]
  refine ⟨⟨a ^ k, k, rfl⟩, ?_⟩
  simp only
  have hm' := hm
  rw [mul_sub, mul_sub, sub_eq_zero] at hm'
  calc a ^ k * (a ^ n₂ * ((m : A) * g₁)) = (m : A) * (a ^ k * (a ^ n₂ * g₁)) := by ring
    _ = (m : A) * (a ^ k * (a ^ n₁ * g₂)) := hm'
    _ = a ^ k * (a ^ n₁ * ((m : A) * g₂)) := by ring

theorem isLocalization (ha : a ∈ I) (φ : (AffineDilatation.Ring I a) →ₐ[A] (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a))) :
    @IsLocalization _ _ (Algebra.algebraMapSubmonoid (AffineDilatation.Ring I a) M) (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a)) _ φ.toRingHom.toAlgebra := by
  let : Algebra (AffineDilatation.Ring I a) (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a)) := φ.toRingHom.toAlgebra
  have hφ : ∀ x : (AffineDilatation.Ring I a), algebraMap (AffineDilatation.Ring I a) (AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a)) x = φ x := fun _ => rfl
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨_, m, hm, rfl⟩
    rw [hφ]
    exact map_units I a M A' φ ⟨m, hm⟩
  · intro y
    obtain ⟨x, m, hxm⟩ := surj I a M A' ha φ y
    exact ⟨⟨x, ⟨algebraMap A (AffineDilatation.Ring I a) (m : A), m, m.2, rfl⟩⟩, by rw [hφ, hφ]; exact hxm⟩
  · intro x₁ x₂ hx
    rw [hφ, hφ] at hx
    exact exists_of_eq I a M A' ha φ x₁ x₂ hx

end LocalizationCompat
end AffineDilatation

end DilatationLocalization
end NOSProofs
end AbelianVarieties
end

section
universe u v
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.DilatationLocalization in
theorem AffineDilatation.exists_algHom_isLocalization_map
    {A : Type u} [CommRing A] (I : Ideal A) (a : A) (ha : a ∈ I)
    (M : Submonoid A) (A' : Type v) [CommRing A'] [Algebra A A'] [IsLocalization M A'] :
    ∃ φ : AffineDilatation.Ring I a →ₐ[A]
        AffineDilatation.Ring (I.map (algebraMap A A')) (algebraMap A A' a),
      @IsLocalization _ _ (Algebra.algebraMapSubmonoid (AffineDilatation.Ring I a) M)
        (AffineDilatation.Ring (I.map (algebraMap A A')) (algebraMap A A' a)) _
        φ.toRingHom.toAlgebra := by
  obtain ⟨φ⟩ := AffineDilatation.LocalizationCompat.nonempty_algHom I a A' ha
  exact ⟨φ, AffineDilatation.LocalizationCompat.isLocalization I a M A' ha φ⟩

end

end Src_DotTwoNeronPort301

section Src_DotTwoQuotientInertiaPort03

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

noncomputable section

namespace FBC0

variable {k : Type u} [CommRing k] {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of k))
  (A : Type u) [CommRing A] [Algebra k A]

abbrev bc : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k A))

def toSec (U : X.Opens) : CommRingCat.of k ⟶ Γ(X, U) :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    fX.appLE ⊤ U ((le_top : U ≤ ⊤).trans (Scheme.Hom.preimage_top fX).ge)

theorem toSec_top : toSec fX ⊤ = (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop := by
  rw [toSec, Scheme.Hom.appLE_top_eq_appTop]
@[simp]
theorem toSec_map {U V : X.Opens} (i : Opposite.op U ⟶ Opposite.op V) :
    toSec fX U ≫ X.presheaf.map i = toSec fX V := by
  rw [toSec, Category.assoc, Scheme.Hom.appLE_map]
  rfl

@[simp]
theorem toSec_map_assoc {U V : X.Opens} (i : Opposite.op U ⟶ Opposite.op V) {Z : _} (h : _ ⟶ Z) :
    toSec fX U ≫ X.presheaf.map i ≫ h = toSec fX V ≫ h := by
  simp only [← Category.assoc]
  apply eq_whisker
  try simp only [Category.assoc]
  apply toSec_map
  all_goals assumption


abbrev toSecA (U : X.Opens) :
    CommRingCat.of A ⟶ Γ(pullback fX (bc A), (pullback.fst fX (bc A)) ⁻¹ᵁ U) :=
  toSec (pullback.snd fX (bc A)) ((pullback.fst fX (bc A)) ⁻¹ᵁ U)

theorem appLE_congrHom {Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V (h ▸ e) :=
  AlgebraicGeometry.Scheme.Hom.appLE_congr_hom h U V e (h ▸ e)

theorem toSec_app (U : X.Opens) :
    toSec fX U ≫ (pullback.fst fX (bc A)).app U =
      CommRingCat.ofHom (algebraMap k A) ≫ toSecA fX A U := by
  rw [toSec, toSecA, toSec, Category.assoc, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
    appLE_congrHom pullback.condition, ← Scheme.Hom.appLE_comp_appLE _ _ ⊤ ⊤ _ le_top,
    Scheme.Hom.appLE_top_eq_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]

theorem isPushout_toSec_app {U : X.Opens} (hU : IsAffineOpen U) :
    IsPushout (CommRingCat.ofHom (algebraMap k A)) (toSec fX U) (toSecA fX A U)
      ((pullback.fst fX (bc A)).app U) := by
  set fst := pullback.fst fX (bc A) with hfst
  set snd := pullback.snd fX (bc A) with hsnd
  have hbc : MorphismProperty.IsStableUnderBaseChange
      (fun {X Y : Scheme.{u}} (h : X ⟶ Y) => IsAffineHom h) :=
    isAffineHom_isStableUnderBaseChange
  have : IsAffineHom fst :=
    hbc.of_isPullback (IsPullback.of_hasPullback fX (bc A)).flip inferInstance
  have hU' : IsAffineOpen (fst ⁻¹ᵁ U) := hU.preimage fst
  have : IsAffine U := hU
  have : IsAffine (fst ⁻¹ᵁ U) := hU'
  have sq : IsPullback (fst ∣_ U) ((fst ⁻¹ᵁ U).ι ≫ snd) (U.ι ≫ fX) (bc A) :=
    (isPullback_morphismRestrict fst U).paste_vert (IsPullback.of_hasPullback fX (bc A))
  have c1 : (fst ∣_ U) ≫ hU.isoSpec.hom = hU'.isoSpec.hom ≫ Spec.map (fst.app U) := by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec fst hU hU' (le_refl (fst ⁻¹ᵁ U))
    rw [Scheme.Hom.appLE_eq_app, IsAffineOpen.fromSpec, IsAffineOpen.fromSpec,
      Category.assoc, ← morphismRestrict_ι] at h
    simp only [← Category.assoc] at h
    rw [cancel_mono] at h
    rw [← cancel_mono hU.isoSpec.inv, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, h, Iso.hom_inv_id_assoc]
  have c2 : ((fst ⁻¹ᵁ U).ι ≫ snd) ≫ (Iso.refl _).hom = hU'.isoSpec.hom ≫ Spec.map (toSecA fX A U)
    := by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec snd (isAffineOpen_top _) hU' le_top
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, IsAffineOpen.fromSpec,
      Category.assoc] at h
    rw [Iso.refl_hom, Category.comp_id, toSecA, toSec, Spec.map_comp, ← cancel_epi hU'.isoSpec.inv,
      Iso.inv_hom_id_assoc, h]
  have c3 : (U.ι ≫ fX) ≫ (Iso.refl _).hom = hU.isoSpec.hom ≫ Spec.map (toSec fX U) := by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec fX (isAffineOpen_top _) hU le_top
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, IsAffineOpen.fromSpec,
      Category.assoc] at h
    rw [Iso.refl_hom, Category.comp_id, toSec, Spec.map_comp, ← cancel_epi hU.isoSpec.inv,
      Iso.inv_hom_id_assoc, h]
  have sq' : IsPullback (Spec.map (fst.app U)) (Spec.map (toSecA fX A U)) (Spec.map (toSec fX U))
      (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
    sq.of_iso hU'.isoSpec hU.isoSpec (Iso.refl _) (Iso.refl _) c1 c2 c3
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
  have sq'' : IsPullback (fst.app U).op (toSecA fX A U).op (toSec fX U).op
      (CommRingCat.ofHom (algebraMap k A)).op :=
    IsPullback.of_map Scheme.Spec (congrArg Quiver.Hom.op (toSec_app fX A U)) sq'
  exact sq''.unop

end FBC0

namespace FBC0

section Over

variable (k : Type u) [CommRing k]

scoped instance secAlgebra (X : Scheme.{u}) [X.Over (Spec (CommRingCat.of k))] (U : X.Opens) :
    Algebra k Γ(X, U) :=
  (toSec (X ↘ Spec (CommRingCat.of k)) U).hom.toAlgebra

theorem algebraMap_sec (X : Scheme.{u}) [X.Over (Spec (CommRingCat.of k))] (U : X.Opens) :
    algebraMap k Γ(X, U) = (toSec (X ↘ Spec (CommRingCat.of k)) U).hom := rfl

variable (X : Scheme.{u}) [X.Over (Spec (CommRingCat.of k))]

def resAlgHom {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →ₐ[k] Γ(X, V) :=
  { (X.presheaf.map (homOfLE h).op).hom with
    commutes' := fun a => by
      change (toSec (X ↘ Spec (CommRingCat.of k)) U ≫ X.presheaf.map (homOfLE h).op) a =
        toSec (X ↘ Spec (CommRingCat.of k)) V a
      rw [toSec_map] }

@[local simp] theorem resAlgHom_apply {U V : X.Opens} (h : V ≤ U) (s : Γ(X, U)) :
    resAlgHom k X h s = X.presheaf.map (homOfLE h).op s := rfl

abbrev res {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →ₗ[k] Γ(X, V) := (resAlgHom k X h).toLinearMap

@[local simp] theorem res_apply {U V : X.Opens} (h : V ≤ U) (s : Γ(X, U)) :
    res k X h s = X.presheaf.map (homOfLE h).op s := rfl

variable (A : Type u) [CommRing A] [Algebra k A]

abbrev XA : Scheme.{u} := pullback (X ↘ Spec (CommRingCat.of k)) (bc A)

abbrev fstA : XA k X A ⟶ X := pullback.fst (X ↘ Spec (CommRingCat.of k)) (bc A)

scoped instance secAlgebraK (W : (XA k X A).Opens) : Algebra k Γ(XA k X A, W) :=
  ((algebraMap A Γ(XA k X A, W)).comp (algebraMap k A)).toAlgebra

scoped instance isScalarTower_secK (W : (XA k X A).Opens) : IsScalarTower k A Γ(XA k X A, W) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

def appAlgHom (V : X.Opens) : Γ(X, V) →ₐ[k] Γ(XA k X A, (fstA k X A) ⁻¹ᵁ V) :=
  { ((fstA k X A).app V).hom with
    commutes' := fun a => by
      change (toSec (X ↘ Spec (CommRingCat.of k)) V ≫ (fstA k X A).app V) a =
        (CommRingCat.ofHom (algebraMap k A) ≫ toSecA (X ↘ Spec (CommRingCat.of k)) A V) a
      rw [toSec_app] }

@[local simp] theorem appAlgHom_apply (V : X.Opens) (s : Γ(X, V)) :
    appAlgHom k X A V s = (fstA k X A).app V s := rfl

scoped instance appAlgebra (V : X.Opens) : Algebra Γ(X, V) Γ(XA k X A, (fstA k X A) ⁻¹ᵁ V) :=
  ((fstA k X A).app V).hom.toAlgebra

scoped instance isScalarTower_app (V : X.Opens) : IsScalarTower k Γ(X, V) Γ(XA k X A, (fstA k X A)
  ⁻¹ᵁ V) :=
  IsScalarTower.of_algebraMap_eq fun a => ((appAlgHom k X A V).commutes a).symm

def baseChangeSections (V : X.Opens) : A ⊗[k] Γ(X, V) →ₐ[A] Γ(XA k X A, (fstA k X A) ⁻¹ᵁ V) :=
  Algebra.TensorProduct.lift (Algebra.ofId A _) (appAlgHom k X A V) fun _ _ => Commute.all _ _

@[local simp] theorem baseChangeSections_tmul (V : X.Opens) (a : A) (s : Γ(X, V)) :
    baseChangeSections k X A V (a ⊗ₜ s) = algebraMap A _ a * (fstA k X A).app V s :=
  Algebra.TensorProduct.lift_tmul _ _ _ a s

theorem preimage_mono {U V : X.Opens} (h : V ≤ U) : (fstA k X A) ⁻¹ᵁ V ≤ (fstA k X A) ⁻¹ᵁ U :=
  fun _ hx => h hx

theorem res_baseChangeSections {U V : X.Opens} (h : V ≤ U) (x : A ⊗[k] Γ(X, U)) :
    res A (XA k X A) (preimage_mono k X A h) (baseChangeSections k X A U x) =
      baseChangeSections k X A V (LinearMap.lTensor A (res k X h) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a s =>
    rw [LinearMap.lTensor_tmul, res_apply, baseChangeSections_tmul, baseChangeSections_tmul,
      res_apply, map_mul]
    congr 1
    · change (toSec (XA k X A ↘ _) _ ≫ (XA k X A).presheaf.map _) a = toSec (XA k X A ↘ _) _ a
      rw [toSec_map]
    · exact (ConcreteCategory.congr_hom ((fstA k X A).naturality (homOfLE h).op) s).symm

theorem isPushout_sections {U : X.Opens} (hU : IsAffineOpen U) :
    Algebra.IsPushout k A Γ(X, U) Γ(XA k X A, (fstA k X A) ⁻¹ᵁ U) :=
  CommRingCat.isPushout_iff_isPushout.mp (isPushout_toSec_app (X ↘ Spec (CommRingCat.of k)) A hU)

theorem baseChangeSections_eq_equiv {U : X.Opens} (hU : IsAffineOpen U) :
    haveI := isPushout_sections k X A hU
    (baseChangeSections k X A U : A ⊗[k] Γ(X, U) → _) =
      Algebra.IsPushout.equiv k A Γ(X, U) (Γ(XA k X A, (fstA k X A) ⁻¹ᵁ U)) := by
  have := isPushout_sections k X A hU
  have : baseChangeSections k X A U = (Algebra.IsPushout.equiv k A Γ(X, U)
      Γ(XA k X A, (fstA k X A) ⁻¹ᵁ U)).toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro a s
    rw [baseChangeSections_tmul]
    change _ = Algebra.IsPushout.equiv k A Γ(X, U) Γ(XA k X A, (fstA k X A) ⁻¹ᵁ U) (a ⊗ₜ s)
    rw [Algebra.IsPushout.equiv_tmul]
    rfl
  exact congrArg (fun f : _ →ₐ[A] _ => (f : A ⊗[k] Γ(X, U) → _)) this

theorem bijective_baseChangeSections {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (baseChangeSections k X A U) := by
  have := isPushout_sections k X A hU
  rw [baseChangeSections_eq_equiv k X A hU]
  exact (Algebra.IsPushout.equiv k A Γ(X, U) _).bijective

end Over

end FBC0

namespace FBC0

open TopologicalSpace Opposite

section Sheaf

variable {Y : Scheme.{u}} {ι : Type u} (W : ι → Y.Opens) (V : Y.Opens) (hle : ∀ i, W i ≤ V) (hV : V
  ≤ iSup W)

include hV in
theorem sections_ext (s t : Γ(Y, V)) (h : ∀ i, Y.presheaf.map (homOfLE (hle i)).op s =
  Y.presheaf.map (homOfLE (hle i)).op t) :
    s = t :=
  TopCat.Sheaf.eq_of_locally_eq' Y.sheaf W V (fun i => homOfLE (hle i)) hV s t h
include hV in
theorem sections_glue (p : ∀ i, Γ(Y, W i))
    (hp : ∀ i j, Y.presheaf.map (homOfLE inf_le_left).op (p i) = Y.presheaf.map (homOfLE
      inf_le_right).op (p j)) :
    ∃ s : Γ(Y, V), ∀ i, Y.presheaf.map (homOfLE (hle i)).op s = p i := by
  have hc : TopCat.Presheaf.IsCompatible Y.sheaf.1 W p := fun i j => hp i j
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' Y.sheaf W V (fun i => homOfLE (hle i)) hV
    p hc
  exact ⟨s, hs⟩

end Sheaf

theorem bijective_of_flat_of_exact
    {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A] [Module.Flat k A]
    {M P Q : Type u} [AddCommGroup M] [AddCommGroup P] [AddCommGroup Q] [Module k M] [Module k P]
      [Module k Q]
    {M' P' Q' : Type u} [AddCommGroup M'] [AddCommGroup P'] [AddCommGroup Q']
    [Module k M'] [Module k P'] [Module k Q']
    (ρ : M →ₗ[k] P) (δ : P →ₗ[k] Q) (hρ : Function.Injective ρ) (hex : Function.Exact ρ δ)
    (ρ' : M' →ₗ[k] P') (δ' : P' →ₗ[k] Q') (hρ' : Function.Injective ρ') (hex' : Function.Exact ρ'
      δ')
    (α : A ⊗[k] M →ₗ[k] M') (β : A ⊗[k] P →ₗ[k] P') (γ : A ⊗[k] Q →ₗ[k] Q')
    (hαβ : β ∘ₗ (ρ.lTensor A) = ρ' ∘ₗ α) (hβγ : γ ∘ₗ (δ.lTensor A) = δ' ∘ₗ β)
    (hβ : Function.Bijective β) (hγ : Function.Injective γ) :
    Function.Bijective α := by
  have hρA : Function.Injective (ρ.lTensor A) := Module.Flat.lTensor_preserves_injective_linearMap
    ρ hρ
  have hexA : Function.Exact (ρ.lTensor A) (δ.lTensor A) := Module.Flat.lTensor_exact A hex
  constructor
  · intro x y hxy
    apply hρA
    apply hβ.1
    have := congrArg ρ' hxy
    rwa [← LinearMap.comp_apply (f := ρ'), ← LinearMap.comp_apply (f := ρ'), ← hαβ] at this
  · intro m'
    obtain ⟨p, hp⟩ := hβ.2 (ρ' m')
    have hδp : δ.lTensor A p = 0 := by
      apply hγ
      rw [map_zero, ← LinearMap.comp_apply, hβγ, LinearMap.comp_apply, hp]
      exact hex' |>.apply_apply_eq_zero m'
    obtain ⟨m, rfl⟩ := (hexA p).mp hδp
    refine ⟨m, hρ' ?_⟩
    rw [← LinearMap.comp_apply, ← hαβ, LinearMap.comp_apply, hp]

section Cech

variable (k : Type u) [CommRing k] (X : Scheme.{u}) [X.Over (Spec (CommRingCat.of k))]
  (A : Type u) [CommRing A] [Algebra k A]

abbrev resPi {ι : Type u} {V : X.Opens} (W : ι → X.Opens) (hle : ∀ i, W i ≤ V) :
    Γ(X, V) →ₗ[k] (∀ i, Γ(X, W i)) :=
  LinearMap.pi fun i => res k X (hle i)

theorem injective_resPi {ι : Type u} {V : X.Opens} (W : ι → X.Opens) (hle : ∀ i, W i ≤ V) (hV : V ≤
  iSup W) :
    Function.Injective (resPi k X W hle) := by
  intro s t hst
  refine sections_ext W V hle hV s t fun i => ?_
  have := congrFun hst i
  exact this

theorem piRight_lTensor_resPi {ι : Type u} [Fintype ι] [DecidableEq ι] {V : X.Opens} (W : ι →
  X.Opens)
    (hle : ∀ i, W i ≤ V) (x : A ⊗[k] Γ(X, V)) (i : ι) :
    TensorProduct.piRight k k A (fun i => Γ(X, W i)) (LinearMap.lTensor A (resPi k X W hle) x) i =
      LinearMap.lTensor A (res k X (hle i)) x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul a s => simp [TensorProduct.piRight_apply]

theorem injective_baseChangeSections [Module.Flat k A] {V : X.Opens} (hV : IsCompact (V : Set X)) :
    Function.Injective (baseChangeSections k X A V) := by
  classical
  have hbasis := X.isBasis_affineOpens
  obtain ⟨ι, hfin, W, hWaff, hWle, hVW⟩ : ∃ (ι : Type u) (_ : Fintype ι) (W : ι → X.Opens),
      (∀ i, IsAffineOpen (W i)) ∧ (∀ i, W i ≤ V) ∧ V ≤ iSup W := by
    have hcov : (V : Set X) ⊆ ⋃ U ∈ {U : X.Opens | IsAffineOpen U ∧ U ≤ V}, (U : Set X) := by
      intro x hx
      obtain ⟨U, hU, hxU, hUV⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp hbasis hx
      exact Set.mem_biUnion (x := U) (show U ∈ {U : X.Opens | IsAffineOpen U ∧ U ≤ V} from ⟨hU,
        hUV⟩) hxU
    obtain ⟨t, htsub, htfin, hVt⟩ := hV.elim_finite_subcover_image (fun U hU => U.isOpen) hcov
    have := htfin.fintype
    refine ⟨t, inferInstance, fun U => U.1, fun U => (htsub U.2).1, fun U => (htsub U.2).2, ?_⟩
    intro x hx
    obtain ⟨U, hUt, hxU⟩ := Set.mem_iUnion₂.mp (hVt hx)
    exact Opens.mem_iSup.mpr ⟨⟨U, hUt⟩, hxU⟩
  have := hfin
  intro x y hxy
  have hcomp : LinearMap.lTensor A (resPi k X W hWle) x = LinearMap.lTensor A (resPi k X W hWle) y
    := by
    apply (TensorProduct.piRight k k A (fun i => Γ(X, W i))).injective
    funext i
    rw [piRight_lTensor_resPi, piRight_lTensor_resPi]
    apply (bijective_baseChangeSections k X A (hWaff i)).1
    rw [← res_baseChangeSections, ← res_baseChangeSections, hxy]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ (injective_resPi k X W hWle hVW) hcomp

theorem res_res {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (s : Γ(X, U)) :
    res k X h₂ (res k X h₁ s) = res k X (h₂.trans h₁) s := by
  change (X.presheaf.map (homOfLE h₁).op ≫ X.presheaf.map (homOfLE h₂).op) s = X.presheaf.map _ s
  rw [← Functor.map_comp]
  rfl

theorem exists_finite_affine_cover {V : X.Opens} (hV : IsCompact (V : Set X)) :
    ∃ (ι : Type u) (_ : Fintype ι) (W : ι → X.Opens), (∀ i, IsAffineOpen (W i)) ∧ (∀ i, W i ≤ V) ∧
      V ≤ iSup W := by
  classical
  have hbasis := X.isBasis_affineOpens
  have hcov : (V : Set X) ⊆ ⋃ U ∈ {U : X.Opens | IsAffineOpen U ∧ U ≤ V}, (U : Set X) := by
    intro x hx
    obtain ⟨U, hU, hxU, hUV⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp hbasis hx
    exact Set.mem_biUnion (x := U) (show U ∈ {U : X.Opens | IsAffineOpen U ∧ U ≤ V} from ⟨hU, hUV⟩)
      hxU
  obtain ⟨t, htsub, htfin, hVt⟩ := hV.elim_finite_subcover_image (fun U hU => U.isOpen) hcov
  have := htfin.fintype
  refine ⟨t, inferInstance, fun U => U.1, fun U => (htsub U.2).1, fun U => (htsub U.2).2, ?_⟩
  intro x hx
  obtain ⟨U, hUt, hxU⟩ := Set.mem_iUnion₂.mp (hVt hx)
  exact Opens.mem_iSup.mpr ⟨⟨U, hUt⟩, hxU⟩

abbrev cechDiff {ι : Type u} (U : ι → X.Opens) :
    (∀ i, Γ(X, U i)) →ₗ[k] (∀ ij : ι × ι, Γ(X, U ij.1 ⊓ U ij.2)) :=
  LinearMap.pi fun ij => res k X inf_le_left ∘ₗ LinearMap.proj ij.1 - res k X inf_le_right ∘ₗ
    LinearMap.proj ij.2

theorem exact_resPi_cechDiff {ι : Type u} {V : X.Opens} (U : ι → X.Opens) (hle : ∀ i, U i ≤ V) (hV
  : V ≤ iSup U) :
    Function.Exact (resPi k X U hle) (cechDiff k X U) := by
  intro p
  constructor
  · intro hp
    have hp' : ∀ i j, X.presheaf.map (homOfLE inf_le_left).op (p i) = X.presheaf.map (homOfLE
      inf_le_right).op (p j) :=
      fun i j => sub_eq_zero.mp (congrFun hp (i, j))
    obtain ⟨s, hs⟩ := sections_glue U V hle hV p hp'
    exact ⟨s, funext hs⟩
  · rintro ⟨s, rfl⟩
    funext ij
    change res k X _ (res k X _ s) - res k X _ (res k X _ s) = 0
    rw [res_res, res_res, sub_self]

theorem bijective_baseChangeSections_top [CompactSpace X] [QuasiSeparatedSpace X] [Module.Flat k A]
  :
    Function.Bijective (baseChangeSections k X A ⊤) := by
  classical
  obtain ⟨ι, hfin, U, hUaff, -, hXU⟩ := exists_finite_affine_cover X (V := ⊤)
    (by simpa using isCompact_univ)
  have := hfin
  let U' : ι → (XA k X A).Opens := fun i => (fstA k X A) ⁻¹ᵁ (U i)
  have hle' : ∀ i, U' i ≤ (fstA k X A) ⁻¹ᵁ ⊤ := fun i => preimage_mono k X A le_top
  have hXU' : (fstA k X A) ⁻¹ᵁ ⊤ ≤ iSup U' := by
    intro x _
    have hx : (fstA k X A).base x ∈ (iSup U : X.Opens) := hXU trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  let ρ := resPi k X U (fun _ => le_top)
  let δ := cechDiff k X U
  let ρ' : Γ(XA k X A, (fstA k X A) ⁻¹ᵁ ⊤) →ₗ[k] (∀ i, Γ(XA k X A, U' i)) :=
    (resPi A (XA k X A) U' hle').restrictScalars k
  let δ' : (∀ i, Γ(XA k X A, U' i)) →ₗ[k] (∀ ij : ι × ι, Γ(XA k X A, U' ij.1 ⊓ U' ij.2)) :=
    (cechDiff A (XA k X A) U').restrictScalars k
  let α : A ⊗[k] Γ(X, ⊤) →ₗ[k] Γ(XA k X A, (fstA k X A) ⁻¹ᵁ ⊤) :=
    (baseChangeSections k X A ⊤).toLinearMap.restrictScalars k
  let eP := TensorProduct.piRight k k A (fun i => Γ(X, U i))
  let eQ := TensorProduct.piRight k k A (fun ij : ι × ι => Γ(X, U ij.1 ⊓ U ij.2))
  let β : A ⊗[k] (∀ i, Γ(X, U i)) →ₗ[k] (∀ i, Γ(XA k X A, U' i)) :=
    (LinearMap.pi fun i => (baseChangeSections k X A (U i)).toLinearMap.restrictScalars k ∘ₗ
      LinearMap.proj i) ∘ₗ
      eP.toLinearMap
  let γ : A ⊗[k] (∀ ij : ι × ι, Γ(X, U ij.1 ⊓ U ij.2)) →ₗ[k] (∀ ij : ι × ι, Γ(XA k X A, U' ij.1 ⊓
    U' ij.2)) :=
    (LinearMap.pi fun ij => (baseChangeSections k X A (U ij.1 ⊓ U
      ij.2)).toLinearMap.restrictScalars k ∘ₗ
      LinearMap.proj ij) ∘ₗ eQ.toLinearMap
  have hαβ : β ∘ₗ (ρ.lTensor A) = ρ' ∘ₗ α := by
    apply TensorProduct.ext'
    intro a s
    funext i
    change baseChangeSections k X A (U i) (eP (a ⊗ₜ ρ s) i) = res A (XA k X A) (hle' i)
      (baseChangeSections k X A ⊤ (a ⊗ₜ s))
    rw [res_baseChangeSections k X A (le_top : U i ≤ ⊤), LinearMap.lTensor_tmul]
    simp only [eP, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
    rfl
  have hβγ : γ ∘ₗ (δ.lTensor A) = δ' ∘ₗ β := by
    apply TensorProduct.ext'
    intro a p
    funext ij
    change baseChangeSections k X A _ (eQ (a ⊗ₜ δ p) ij) =
      res A (XA k X A) _ (baseChangeSections k X A (U ij.1) (eP (a ⊗ₜ p) ij.1)) -
        res A (XA k X A) _ (baseChangeSections k X A (U ij.2) (eP (a ⊗ₜ p) ij.2))
    rw [res_baseChangeSections k X A (inf_le_left : U ij.1 ⊓ U ij.2 ≤ U ij.1),
      res_baseChangeSections k X A (inf_le_right : U ij.1 ⊓ U ij.2 ≤ U ij.2)]
    simp only [eP, eQ, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
    change baseChangeSections k X A _ (a ⊗ₜ (res k X _ (p ij.1) - res k X _ (p ij.2))) = _
    rw [TensorProduct.tmul_sub, map_sub]
    rfl
  have hρ : Function.Injective ρ := injective_resPi k X U _ hXU
  have hex : Function.Exact ρ δ := exact_resPi_cechDiff k X U _ hXU
  have hρ' : Function.Injective ρ' := injective_resPi A (XA k X A) U' hle' hXU'
  have hex' : Function.Exact ρ' δ' := exact_resPi_cechDiff A (XA k X A) U' hle' hXU'
  have hβ : Function.Bijective β := by
    have hg : Function.Bijective (fun (q : ∀ i, A ⊗[k] Γ(X, U i)) (i : ι) => baseChangeSections k X
      A (U i) (q i)) :=
      ⟨fun q q' h => funext fun i => (bijective_baseChangeSections k X A (hUaff i)).1 (congrFun h
        i),
       fun r => ⟨fun i => ((bijective_baseChangeSections k X A (hUaff i)).2 (r i)).choose,
         funext fun i => ((bijective_baseChangeSections k X A (hUaff i)).2 (r i)).choose_spec⟩⟩
    have hβeq : (β : A ⊗[k] (∀ i, Γ(X, U i)) → ∀ i, Γ(XA k X A, U' i)) =
        (fun (q : ∀ i, A ⊗[k] Γ(X, U i)) (i : ι) => baseChangeSections k X A (U i) (q i)) ∘ eP :=
          rfl
    rw [hβeq]
    exact hg.comp eP.bijective
  have hγ : Function.Injective γ := by
    intro x y hxy
    apply eQ.injective
    funext ij
    have hc : IsCompact ((U ij.1 ⊓ U ij.2 : X.Opens) : Set X) :=
      QuasiSeparatedSpace.inter_isCompact _ _ (U ij.1).isOpen (hUaff ij.1).isCompact (U
        ij.2).isOpen (hUaff ij.2).isCompact
    exact injective_baseChangeSections k X A hc (congrFun hxy ij)
  exact bijective_of_flat_of_exact ρ δ hρ hex ρ' δ' hρ' hex' α β γ hαβ hβγ hβ hγ

end Cech

section Final

variable {k : Type u} [CommRing k] {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of k))
  (A : Type u) [CommRing A] [Algebra k A]

theorem isPushout_appTop [CompactSpace X] [QuasiSeparatedSpace X] [Module.Flat k A] :
    IsPushout (CommRingCat.ofHom (algebraMap k A))
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop)
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (pullback.snd fX (Spec.map (CommRingCat.ofHom (algebraMap k A)))).appTop)
      (pullback.fst fX (Spec.map (CommRingCat.ofHom (algebraMap k A)))).appTop := by
  let : X.Over (Spec (CommRingCat.of k)) := ⟨fX⟩
  have hbij := bijective_baseChangeSections_top k X A
  let e : A ⊗[k] Γ(X, ⊤) ≃ₐ[A] Γ(XA k X A, (fstA k X A) ⁻¹ᵁ ⊤) :=
    AlgEquiv.ofBijective (baseChangeSections k X A ⊤) hbij
  have h0 := CommRingCat.isPushout_tensorProduct k A Γ(X, ⊤)
  refine IsPushout.of_iso h0 (Iso.refl _) (Iso.refl _) (Iso.refl _) e.toRingEquiv.toCommRingCatIso
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) ?_ ?_ ?_
  · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp, ← toSec_top]
    rfl
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    refine RingHom.ext fun a => ?_
    change e (a ⊗ₜ 1) = _
    change baseChangeSections k X A ⊤ (a ⊗ₜ 1) = _
    rw [baseChangeSections_tmul, map_one, mul_one]
    change (toSec (pullback.snd (X ↘ Spec (CommRingCat.of k)) (bc A)) ⊤) a = _
    rw [toSec_top]
    rfl
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    refine RingHom.ext fun s => ?_
    change e (1 ⊗ₜ s) = _
    change baseChangeSections k X A ⊤ (1 ⊗ₜ s) = _
    rw [baseChangeSections_tmul, map_one, one_mul]
    rfl

theorem bijective_appTop_snd {k : Type u} [Field k] {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of
  k))
    [CompactSpace X] [QuasiSeparatedSpace X]
    (hX : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop).hom)
    (A : Type u) [CommRing A] [Algebra k A] :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (pullback.snd fX (Spec.map (CommRingCat.ofHom (algebraMap k A)))).appTop).hom := by
  have h := isPushout_appTop fX A
  have : IsIso ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop) := by
    have : IsIso ((forget CommRingCat).map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop))
      :=
      (isIso_iff_bijective _).mpr hX
    exact isIso_of_reflects_iso _ (forget CommRingCat)
  have := h.isIso_inl_of_isIso
  exact ConcreteCategory.bijective_of_isIso _

end Final

end FBC0

end

end isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat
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
open AlgebraicCurves.Geometry.Schemes.Proofs.isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct in
theorem AlgebraicGeometry.isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat
    {k : Type u} [CommRing k] {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of k))
    [CompactSpace X] [QuasiSeparatedSpace X]
    (A : Type u) [CommRing A] [Algebra k A] [Module.Flat k A] :
    IsPushout (CommRingCat.ofHom (algebraMap k A))
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop)
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (pullback.snd fX (Spec.map (CommRingCat.ofHom (algebraMap k A)))).appTop)
      (pullback.fst fX (Spec.map (CommRingCat.ofHom (algebraMap k A)))).appTop :=
  FBC0.isPushout_appTop fX A
end

end Src_DotTwoQuotientInertiaPort03

section Src_DotTwoTamePort055

noncomputable section

open scoped Polynomial
open scoped BigOperators

namespace AlgebraicNumberTheory
namespace Valuations

def henselFactorization_lowPart {R : Type*} [Semiring R] (N : ℕ) (P : R[X]) : R[X] :=
  Finset.sum (Finset.range (N + 1)) fun i => Polynomial.monomial i (P.coeff i)

theorem henselFactorization_lowPart_coeff_of_le
    {R : Type*} [Semiring R] {N n : ℕ} (P : R[X]) (hn : n ≤ N) :
    (henselFactorization_lowPart N P).coeff n = P.coeff n := by
  classical
  unfold henselFactorization_lowPart
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single n]
  · exact Polynomial.coeff_monomial_same n (P.coeff n)
  · intro b _hb hbn
    exact Polynomial.coeff_monomial_of_ne _ hbn.symm
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))

theorem henselFactorization_lowPart_coeff_eq_zero_of_lt
    {R : Type*} [Semiring R] {N n : ℕ} (P : R[X]) (hn : N < n) :
    (henselFactorization_lowPart N P).coeff n = 0 := by
  classical
  unfold henselFactorization_lowPart
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero ?_
  intro b hb
  have hbn : b ≠ n := by
    intro hbn
    have hn_le : n ≤ N := Nat.lt_succ_iff.mp (by simpa [hbn] using hb)
    exact (Nat.not_lt_of_ge hn_le) hn
  exact Polynomial.coeff_monomial_of_ne _ hbn.symm

theorem henselFactorization_lowPart_natDegree_le
    {R : Type*} [Semiring R] (N : ℕ) (P : R[X]) :
    (henselFactorization_lowPart N P).natDegree ≤ N := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  exact henselFactorization_lowPart_coeff_eq_zero_of_lt (P := P) hn

theorem henselFactorization_lowPart_map_eq_of_high_coeff_mem_ker
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    (N : ℕ) (P : R[X])
    (hhigh : ∀ n : ℕ, N < n → P.coeff n ∈ RingHom.ker φ) :
    (henselFactorization_lowPart N P).map φ = P.map φ := by
  ext n
  by_cases hn : n ≤ N
  · rw [Polynomial.coeff_map, Polynomial.coeff_map,
      henselFactorization_lowPart_coeff_of_le (P := P) hn]
  · have hlt : N < n := Nat.lt_of_not_ge hn
    have hker := hhigh n hlt
    rw [Polynomial.coeff_map, Polynomial.coeff_map,
      henselFactorization_lowPart_coeff_eq_zero_of_lt (P := P) hlt]
    rw [RingHom.mem_ker] at hker
    simpa only [map_zero] using hker.symm

theorem henselFactorization_lowPart_residue_map_eq_of_high_coeff_mem_maximalIdeal
    {R : Type*} [CommRing R] [IsLocalRing R] (N : ℕ) (P : R[X])
    (hhigh : ∀ n : ℕ, N < n → P.coeff n ∈ IsLocalRing.maximalIdeal R) :
    (henselFactorization_lowPart N P).map (IsLocalRing.residue R) =
      P.map (IsLocalRing.residue R) := by
  apply henselFactorization_lowPart_map_eq_of_high_coeff_mem_ker
  intro n hn
  have h := hhigh n hn
  rwa [IsLocalRing.ker_residue]

theorem henselFactorization_correction_after_lowPart_ker
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    {g0 h0 fn p Q : R[X]} (N : ℕ)
    (hcorr :
      ∀ n : ℕ, (g0 * Q + h0 * p - fn).coeff n ∈ RingHom.ker φ)
    (hhigh : ∀ n : ℕ, N < n → Q.coeff n ∈ RingHom.ker φ) :
    (henselFactorization_lowPart N Q).natDegree ≤ N ∧
      ∀ n : ℕ,
        (g0 * henselFactorization_lowPart N Q + h0 * p - fn).coeff n ∈
          RingHom.ker φ := by
  refine ⟨henselFactorization_lowPart_natDegree_le N Q, ?_⟩
  have hmapQ :=
    henselFactorization_lowPart_map_eq_of_high_coeff_mem_ker φ N Q hhigh
  have hmapOld :
      (g0 * Q + h0 * p - fn).map φ = 0 := by
    exact (henselFactorization_map_eq_zero_iff_coeff_mem_ker
      φ (g0 * Q + h0 * p - fn)).2 hcorr
  have hmapNew :
      (g0 * henselFactorization_lowPart N Q + h0 * p - fn).map φ = 0 := by
    calc
      (g0 * henselFactorization_lowPart N Q + h0 * p - fn).map φ =
          g0.map φ * (henselFactorization_lowPart N Q).map φ +
            h0.map φ * p.map φ - fn.map φ := by
        exact henselFactorization_map_mul_add_mul_sub φ g0 h0
          (henselFactorization_lowPart N Q) p fn
      _ = g0.map φ * Q.map φ + h0.map φ * p.map φ - fn.map φ := by
        rw [hmapQ]
      _ = (g0 * Q + h0 * p - fn).map φ := by
        exact (henselFactorization_map_mul_add_mul_sub φ g0 h0 Q p fn).symm
      _ = 0 := hmapOld
  intro n
  exact (henselFactorization_map_eq_zero_iff_coeff_mem_ker
    φ (g0 * henselFactorization_lowPart N Q + h0 * p - fn)).1 hmapNew n

theorem henselFactorization_correction_after_lowPart_ideal
    {R : Type*} [CommRing R] {I : Ideal R}
    {g0 h0 fn p Q : R[X]} (N : ℕ)
    (hcorr :
      ∀ n : ℕ, (g0 * Q + h0 * p - fn).coeff n ∈ I)
    (hhigh : ∀ n : ℕ, N < n → Q.coeff n ∈ I) :
    (henselFactorization_lowPart N Q).natDegree ≤ N ∧
      ∀ n : ℕ,
        (g0 * henselFactorization_lowPart N Q + h0 * p - fn).coeff n ∈ I := by
  let φ : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hcorrKer :
      ∀ n : ℕ, (g0 * Q + h0 * p - fn).coeff n ∈ RingHom.ker φ := by
    intro n
    exact (henselFactorization_mem_ker_quotient_mk_iff I _).2 (hcorr n)
  have hhighKer :
      ∀ n : ℕ, N < n → Q.coeff n ∈ RingHom.ker φ := by
    intro n hn
    exact (henselFactorization_mem_ker_quotient_mk_iff I _).2 (hhigh n hn)
  rcases henselFactorization_correction_after_lowPart_ker
      φ (N := N) (g0 := g0) (h0 := h0) (fn := fn)
      (p := p) (Q := Q) hcorrKer hhighKer with
    ⟨hdeg, hker⟩
  refine ⟨hdeg, ?_⟩
  intro n
  exact (henselFactorization_mem_ker_quotient_mk_iff I _).1 (hker n)

theorem henselFactorization_correction_after_lowPart_span_singleton
    {R : Type*} [CommRing R] {π : R}
    {g0 h0 fn p Q : R[X]} (N : ℕ)
    (hcorr :
      ∀ n : ℕ, (g0 * Q + h0 * p - fn).coeff n ∈
        Ideal.span ({π} : Set R))
    (hhigh : ∀ n : ℕ, N < n → Q.coeff n ∈
      Ideal.span ({π} : Set R)) :
    (henselFactorization_lowPart N Q).natDegree ≤ N ∧
      ∀ n : ℕ,
        (g0 * henselFactorization_lowPart N Q + h0 * p - fn).coeff n ∈
          Ideal.span ({π} : Set R) := by
  exact henselFactorization_correction_after_lowPart_ideal
    (I := Ideal.span ({π} : Set R)) N hcorr hhigh

theorem henselFactorization_natDegree_right_le_tsub_of_mul_natDegree_le
    {k : Type*} [Field k] {g Q : k[X]} {m d : ℕ}
    (hgdeg : g.natDegree = m) (hg : g ≠ 0)
    (hprod : (g * Q).natDegree ≤ d) :
    Q.natDegree ≤ d - m := by
  by_cases hQ : Q = 0
  · rw [hQ, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  · have hsum : m + Q.natDegree ≤ d := by
      simpa only [Polynomial.natDegree_mul hg hQ, hgdeg] using hprod
    exact Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using hsum)

theorem henselFactorization_natDegree_right_le_tsub_of_unit_leading_mul_natDegree_le
    {R : Type*} [CommRing R] {g Q : R[X]} {m d : ℕ}
    (hgunit : IsUnit g.leadingCoeff) (hgdeg : g.natDegree = m)
    (hprod : (g * Q).natDegree ≤ d) :
    Q.natDegree ≤ d - m := by
  by_cases hQ : Q = 0
  · simp [hQ]
  rcases henselFactorization_monic_normalization_of_unit_leadingCoeff
      (g := g) hgunit with
    ⟨u, _hu, hmonic, _hdegree, hnatDegree⟩
  let G : R[X] := Polynomial.C (((u⁻¹ : Rˣ) : R)) * g
  have hGmonic : G.Monic := by
    exact hmonic
  have hGnat : G.natDegree = m := by
    simpa [G, hgdeg] using hnatDegree
  have hinvUnit : IsUnit (((u⁻¹ : Rˣ) : R)) := ⟨u⁻¹, rfl⟩
  have hGprod : (G * Q).natDegree ≤ d := by
    have hrewrite :
        G * Q = Polynomial.C (((u⁻¹ : Rˣ) : R)) * (g * Q) := by
      dsimp [G]
      ring
    rw [hrewrite, Polynomial.natDegree_C_mul_of_isUnit hinvUnit]
    exact hprod
  have hsum : m + Q.natDegree ≤ d := by
    have hmul := hGmonic.natDegree_mul' hQ
    rw [hGnat] at hmul
    simpa [hmul] using hGprod
  exact Nat.le_sub_of_add_le (by simpa [Nat.add_comm] using hsum)

theorem henselFactorization_map_unit_leadingCoeff_natDegree_eq
    {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {g : R[X]} {m : ℕ}
    (hgunit : IsUnit g.leadingCoeff) (hgdeg : g.natDegree = m) :
    IsUnit (g.map φ).leadingCoeff ∧ (g.map φ).natDegree = m := by
  have hlead :
      (g.map φ).leadingCoeff = φ g.leadingCoeff :=
    Polynomial.leadingCoeff_map_eq_of_isUnit_leadingCoeff φ hgunit
  have hnat :
      (g.map φ).natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff φ hgunit
  exact ⟨by
    rw [hlead]
    exact IsUnit.map φ hgunit, by
    rw [hnat, hgdeg]⟩

theorem henselFactorization_quotient_unit_leadingCoeff_natDegree_eq
    {R : Type*} [CommRing R] {I : Ideal R} [Nontrivial (R ⧸ I)]
    {g : R[X]} {m : ℕ}
    (hgunit : IsUnit g.leadingCoeff) (hgdeg : g.natDegree = m) :
    IsUnit (g.map (Ideal.Quotient.mk I)).leadingCoeff ∧
      (g.map (Ideal.Quotient.mk I)).natDegree = m :=
  henselFactorization_map_unit_leadingCoeff_natDegree_eq
    (Ideal.Quotient.mk I) hgunit hgdeg

theorem henselFactorization_span_singleton_quotient_nontrivial_of_mem_maximalIdeal
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R}
    (hπ : π ∈ IsLocalRing.maximalIdeal R) :
    Nontrivial (R ⧸ Ideal.span ({π} : Set R)) := by
  rw [Ideal.Quotient.nontrivial_iff]
  intro htop
  have hle : Ideal.span ({π} : Set R) ≤ IsLocalRing.maximalIdeal R := by
    rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    simpa [hx] using hπ
  have htop_le :
      (⊤ : Ideal R) ≤ IsLocalRing.maximalIdeal R := by
    simpa [htop] using hle
  have hmaxTop : IsLocalRing.maximalIdeal R = ⊤ :=
    le_antisymm le_top htop_le
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top hmaxTop

theorem henselFactorization_span_singleton_quotient_unit_leadingCoeff_natDegree_eq
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R}
    {g : R[X]} {m : ℕ}
    (hπ : π ∈ IsLocalRing.maximalIdeal R)
    (hgunit : IsUnit g.leadingCoeff) (hgdeg : g.natDegree = m) :
    IsUnit
        ((g.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).leadingCoeff) ∧
      (g.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).natDegree = m := by
  let : Nontrivial (R ⧸ Ideal.span ({π} : Set R)) :=
    henselFactorization_span_singleton_quotient_nontrivial_of_mem_maximalIdeal hπ
  exact henselFactorization_quotient_unit_leadingCoeff_natDegree_eq
    (I := Ideal.span ({π} : Set R)) hgunit hgdeg

theorem henselFactorization_residue_sub_mul_natDegree_le
    {R : Type*} [CommRing R] [IsLocalRing R]
    {fn h0 P : R[X]} {a b d : ℕ}
    (hfn : (fn.map (IsLocalRing.residue R)).natDegree ≤ d)
    (hh0 : (h0.map (IsLocalRing.residue R)).natDegree ≤ a)
    (hP : (P.map (IsLocalRing.residue R)).natDegree ≤ b)
    (hab : a + b ≤ d) :
    ((fn - h0 * P).map (IsLocalRing.residue R)).natDegree ≤ d := by
  have hmul :
      (h0.map (IsLocalRing.residue R) *
        P.map (IsLocalRing.residue R)).natDegree ≤ d :=
    (Polynomial.natDegree_mul_le_of_le hh0 hP).trans hab
  have hmap :
      (fn - h0 * P).map (IsLocalRing.residue R) =
        fn.map (IsLocalRing.residue R) -
          h0.map (IsLocalRing.residue R) * P.map (IsLocalRing.residue R) := by
    exact henselFactorization_map_sub_mul (IsLocalRing.residue R) fn h0 P
  rw [hmap]
  simpa using
    (Polynomial.natDegree_sub_le_of_le
      (p := fn.map (IsLocalRing.residue R))
      (q := h0.map (IsLocalRing.residue R) *
        P.map (IsLocalRing.residue R)) hfn hmul)

theorem henselFactorization_map_sub_mul_natDegree_le_of_degree_bounds
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {fn h0 P : R[X]} {a b d : ℕ}
    (hfn : fn.natDegree ≤ d)
    (hh0 : h0.natDegree ≤ a)
    (hP : P.natDegree ≤ b)
    (hab : a + b ≤ d) :
    ((fn - h0 * P).map φ).natDegree ≤ d := by
  have hfnmap : (fn.map φ).natDegree ≤ d :=
    Polynomial.natDegree_map_le.trans hfn
  have hh0map : (h0.map φ).natDegree ≤ a :=
    Polynomial.natDegree_map_le.trans hh0
  have hPmap : (P.map φ).natDegree ≤ b :=
    Polynomial.natDegree_map_le.trans hP
  have hmul :
      (h0.map φ * P.map φ).natDegree ≤ d :=
    (Polynomial.natDegree_mul_le_of_le hh0map hPmap).trans hab
  have hmap :
      (fn - h0 * P).map φ =
        fn.map φ - h0.map φ * P.map φ := by
    exact henselFactorization_map_sub_mul φ fn h0 P
  rw [hmap]
  simpa using
    (Polynomial.natDegree_sub_le_of_le
      (p := fn.map φ) (q := h0.map φ * P.map φ) hfnmap hmul)

theorem henselFactorization_span_singleton_quotient_sub_mul_natDegree_le_of_degree_bounds
    {R : Type*} [CommRing R] {π : R}
    {fn h0 P : R[X]} {a b d : ℕ}
    (hfn : fn.natDegree ≤ d)
    (hh0 : h0.natDegree ≤ a)
    (hP : P.natDegree ≤ b)
    (hab : a + b ≤ d) :
    ((fn - h0 * P).map
      (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).natDegree ≤ d :=
  henselFactorization_map_sub_mul_natDegree_le_of_degree_bounds
    (Ideal.Quotient.mk (Ideal.span ({π} : Set R))) hfn hh0 hP hab

theorem henselFactorization_product_congruence_of_correction
    {R : Type*} [CommRing R] [IsLocalRing R]
    {g0 h0 fn p Q : R[X]}
    (hcorr :
      ∀ n : ℕ, (g0 * Q + h0 * p - fn).coeff n ∈ IsLocalRing.maximalIdeal R) :
    ∀ n : ℕ, (g0 * Q - (fn - h0 * p)).coeff n ∈
      IsLocalRing.maximalIdeal R := by
  intro n
  have heq : g0 * Q - (fn - h0 * p) = g0 * Q + h0 * p - fn := by
    ring
  rw [heq]
  exact hcorr n

theorem henselFactorization_high_coeff_mem_maximalIdeal_of_product_congruence_degree
    {R : Type*} [CommRing R] [IsLocalRing R]
    {g0 Q A : R[X]} {m d : ℕ}
    (hgdeg : (g0.map (IsLocalRing.residue R)).natDegree = m)
    (hg : g0.map (IsLocalRing.residue R) ≠ 0)
    (hcong : ∀ n : ℕ, (g0 * Q - A).coeff n ∈ IsLocalRing.maximalIdeal R)
    (hAdeg : (A.map (IsLocalRing.residue R)).natDegree ≤ d) :
    ∀ n : ℕ, d - m < n → Q.coeff n ∈ IsLocalRing.maximalIdeal R := by
  have hmap :
      (g0 * Q - A).map (IsLocalRing.residue R) = 0 := by
    apply (henselFactorization_map_eq_zero_iff_coeff_mem_ker
      (IsLocalRing.residue R) (g0 * Q - A)).2
    intro n
    have h := hcong n
    rwa [IsLocalRing.ker_residue]
  have hsub :
      g0.map (IsLocalRing.residue R) * Q.map (IsLocalRing.residue R) -
        A.map (IsLocalRing.residue R) = 0 := by
    simpa [henselFactorization_map_mul_sub] using hmap
  have hprod_eq :
      g0.map (IsLocalRing.residue R) * Q.map (IsLocalRing.residue R) =
        A.map (IsLocalRing.residue R) :=
    sub_eq_zero.mp hsub
  have hprod_degree :
      (g0.map (IsLocalRing.residue R) * Q.map (IsLocalRing.residue R)).natDegree ≤ d := by
    rw [hprod_eq]
    exact hAdeg
  have hQdeg :
      (Q.map (IsLocalRing.residue R)).natDegree ≤ d - m :=
    henselFactorization_natDegree_right_le_tsub_of_mul_natDegree_le
      (g := g0.map (IsLocalRing.residue R))
      (Q := Q.map (IsLocalRing.residue R)) hgdeg hg hprod_degree
  intro n hn
  have hcoeff :
      (Q.map (IsLocalRing.residue R)).coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQdeg hn)
  rw [Polynomial.coeff_map] at hcoeff
  have hker : Q.coeff n ∈ RingHom.ker (IsLocalRing.residue R) := by
    rw [RingHom.mem_ker]
    exact hcoeff
  rwa [IsLocalRing.ker_residue] at hker

theorem henselFactorization_high_coeff_mem_span_singleton_of_product_congruence_degree
    {R : Type*} [CommRing R] {π : R}
    {g0 Q A : R[X]} {m d : ℕ}
    (hgunit :
      IsUnit
        ((g0.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).leadingCoeff))
    (hgdeg :
      (g0.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).natDegree = m)
    (hcong : ∀ n : ℕ, (g0 * Q - A).coeff n ∈
      Ideal.span ({π} : Set R))
    (hAdeg :
      (A.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).natDegree ≤ d) :
    ∀ n : ℕ, d - m < n → Q.coeff n ∈ Ideal.span ({π} : Set R) := by
  let φ : R →+* R ⧸ Ideal.span ({π} : Set R) :=
    Ideal.Quotient.mk (Ideal.span ({π} : Set R))
  have hmap :
      (g0 * Q - A).map φ = 0 := by
    simpa [φ] using
      (henselFactorization_map_quotient_eq_zero_iff_coeff_mem
        (Ideal.span ({π} : Set R)) (g0 * Q - A)).2 hcong
  have hsub :
      g0.map φ * Q.map φ - A.map φ = 0 := by
    simpa [henselFactorization_map_mul_sub] using hmap
  have hprod_eq : g0.map φ * Q.map φ = A.map φ :=
    sub_eq_zero.mp hsub
  have hprod_degree : (g0.map φ * Q.map φ).natDegree ≤ d := by
    rw [hprod_eq]
    exact hAdeg
  have hQdeg :
      (Q.map φ).natDegree ≤ d - m :=
    henselFactorization_natDegree_right_le_tsub_of_unit_leading_mul_natDegree_le
      (g := g0.map φ) (Q := Q.map φ) (m := m) (d := d)
      (by simpa [φ] using hgunit) (by simpa [φ] using hgdeg) hprod_degree
  intro n hn
  have hcoeff : (Q.map φ).coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQdeg hn)
  exact
    (henselFactorization_quotient_map_coeff_eq_zero_iff_coeff_mem
      (Ideal.span ({π} : Set R)) Q n).1 (by simpa [φ] using hcoeff)

theorem henselFactorization_high_coeff_mem_maximalIdeal_of_correction_degree
    {R : Type*} [CommRing R] [IsLocalRing R]
    {g0 h0 fn p Q : R[X]} {m d : ℕ}
    (hgdeg : (g0.map (IsLocalRing.residue R)).natDegree = m)
    (hg : g0.map (IsLocalRing.residue R) ≠ 0)
    (hcorr :
      ∀ n : ℕ, (g0 * Q + h0 * p - fn).coeff n ∈
        IsLocalRing.maximalIdeal R)
    (hAdeg : ((fn - h0 * p).map (IsLocalRing.residue R)).natDegree ≤ d) :
    ∀ n : ℕ, d - m < n → Q.coeff n ∈ IsLocalRing.maximalIdeal R := by
  exact henselFactorization_high_coeff_mem_maximalIdeal_of_product_congruence_degree
    (g0 := g0) (Q := Q) (A := fn - h0 * p)
    (m := m) (d := d) hgdeg hg
    (henselFactorization_product_congruence_of_correction hcorr) hAdeg

theorem henselFactorization_high_coeff_mem_span_singleton_of_correction_degree
    {R : Type*} [CommRing R] {π : R}
    {g0 h0 fn p Q : R[X]} {m d : ℕ}
    (hgunit :
      IsUnit
        ((g0.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).leadingCoeff))
    (hgdeg :
      (g0.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).natDegree = m)
    (hcorr :
      ∀ n : ℕ, (g0 * Q + h0 * p - fn).coeff n ∈
        Ideal.span ({π} : Set R))
    (hAdeg :
      ((fn - h0 * p).map
        (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).natDegree ≤ d) :
    ∀ n : ℕ, d - m < n → Q.coeff n ∈ Ideal.span ({π} : Set R) := by
  have hcong :
      ∀ n : ℕ, (g0 * Q - (fn - h0 * p)).coeff n ∈
        Ideal.span ({π} : Set R) := by
    intro n
    have heq : g0 * Q - (fn - h0 * p) = g0 * Q + h0 * p - fn := by
      ring
    rw [heq]
    exact hcorr n
  exact henselFactorization_high_coeff_mem_span_singleton_of_product_congruence_degree
    (π := π) (g0 := g0) (Q := Q) (A := fn - h0 * p)
    (m := m) (d := d) hgunit hgdeg hcong hAdeg

theorem henselFactorization_correction_after_degree_truncation_span_singleton
    {R : Type*} [CommRing R] {π : R}
    {g0 h0 fn p Q : R[X]} {m d : ℕ}
    (hgunit :
      IsUnit
        ((g0.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).leadingCoeff))
    (hgdeg :
      (g0.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).natDegree = m)
    (hcorr :
      ∀ n : ℕ, (g0 * Q + h0 * p - fn).coeff n ∈
        Ideal.span ({π} : Set R))
    (hAdeg :
      ((fn - h0 * p).map
        (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).natDegree ≤ d) :
    (henselFactorization_lowPart (d - m) Q).natDegree ≤ d - m ∧
      ∀ n : ℕ,
        (g0 * henselFactorization_lowPart (d - m) Q + h0 * p - fn).coeff n ∈
          Ideal.span ({π} : Set R) := by
  exact henselFactorization_correction_after_lowPart_span_singleton
    (π := π) (N := d - m) hcorr
    (henselFactorization_high_coeff_mem_span_singleton_of_correction_degree
      (π := π) (g0 := g0) (h0 := h0) (fn := fn) (p := p)
      (Q := Q) (m := m) (d := d) hgunit hgdeg hcorr hAdeg)

theorem henselFactorization_correction_after_division_degree_truncation_span_singleton
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R}
    {a b g0 h0 fn q p e : R[X]} {m d : ℕ}
    (hπ : π ∈ IsLocalRing.maximalIdeal R)
    (hgunit : IsUnit g0.leadingCoeff)
    (hg0nat : g0.natDegree = m)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hdiv : b * fn = g0 * q + p)
    (hfn : fn.natDegree ≤ d)
    (hh0 : h0.natDegree ≤ d - m)
    (hp : p.natDegree ≤ m)
    (hmd : m ≤ d) :
    (henselFactorization_lowPart (d - m) (a * fn + h0 * q)).natDegree ≤ d - m ∧
      ∀ n : ℕ,
        (g0 * henselFactorization_lowPart (d - m) (a * fn + h0 * q) +
            h0 * p - fn).coeff n ∈ Ideal.span ({π} : Set R) := by
  rcases henselFactorization_span_singleton_quotient_unit_leadingCoeff_natDegree_eq
      (π := π) hπ hgunit hg0nat with
    ⟨hgunitQuot, hgdegQuot⟩
  have hcorr :
      ∀ n : ℕ, (g0 * (a * fn + h0 * q) + h0 * p - fn).coeff n ∈
        Ideal.span ({π} : Set R) :=
    henselFactorization_correction_congruence_span_singleton_after_division
      (π := π) hbezFactor hdiv
  have hAdeg :
      ((fn - h0 * p).map
        (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).natDegree ≤ d :=
    henselFactorization_span_singleton_quotient_sub_mul_natDegree_le_of_degree_bounds
      (π := π) (fn := fn) (h0 := h0) (P := p)
      (a := d - m) (b := m) (d := d) hfn hh0 hp (by
        rw [Nat.sub_add_cancel hmd])
  exact henselFactorization_correction_after_degree_truncation_span_singleton
    (π := π) (g0 := g0) (h0 := h0) (fn := fn) (p := p)
    (Q := a * fn + h0 * q) (m := m) (d := d)
    hgunitQuot hgdegQuot hcorr hAdeg

theorem henselFactorization_correction_after_lowPart
    {R : Type*} [CommRing R] [IsLocalRing R]
    {g0 h0 fn p Q : R[X]} (N : ℕ)
    (hcorr :
      ∀ n : ℕ, (g0 * Q + h0 * p - fn).coeff n ∈ IsLocalRing.maximalIdeal R)
    (hhigh : ∀ n : ℕ, N < n → Q.coeff n ∈ IsLocalRing.maximalIdeal R) :
    (henselFactorization_lowPart N Q).natDegree ≤ N ∧
      ∀ n : ℕ,
        (g0 * henselFactorization_lowPart N Q + h0 * p - fn).coeff n ∈
          IsLocalRing.maximalIdeal R := by
  refine ⟨henselFactorization_lowPart_natDegree_le N Q, ?_⟩
  have hmapQ :=
    henselFactorization_lowPart_residue_map_eq_of_high_coeff_mem_maximalIdeal
      N Q hhigh
  have hmapOld :
      (g0 * Q + h0 * p - fn).map (IsLocalRing.residue R) = 0 := by
    apply (henselFactorization_map_eq_zero_iff_coeff_mem_ker
      (IsLocalRing.residue R) (g0 * Q + h0 * p - fn)).2
    intro n
    have h := hcorr n
    rwa [IsLocalRing.ker_residue]
  have hmapNew :
      (g0 * henselFactorization_lowPart N Q + h0 * p - fn).map
        (IsLocalRing.residue R) = 0 := by
    calc
      (g0 * henselFactorization_lowPart N Q + h0 * p - fn).map
          (IsLocalRing.residue R) =
          g0.map (IsLocalRing.residue R) *
            (henselFactorization_lowPart N Q).map (IsLocalRing.residue R) +
              h0.map (IsLocalRing.residue R) * p.map (IsLocalRing.residue R) -
                fn.map (IsLocalRing.residue R) := by
        exact henselFactorization_map_mul_add_mul_sub (IsLocalRing.residue R) g0 h0
          (henselFactorization_lowPart N Q) p fn
      _ = g0.map (IsLocalRing.residue R) * Q.map (IsLocalRing.residue R) +
            h0.map (IsLocalRing.residue R) * p.map (IsLocalRing.residue R) -
              fn.map (IsLocalRing.residue R) := by
        rw [hmapQ]
      _ = (g0 * Q + h0 * p - fn).map (IsLocalRing.residue R) := by
        exact (henselFactorization_map_mul_add_mul_sub (IsLocalRing.residue R) g0 h0 Q p fn).symm
      _ = 0 := hmapOld
  intro n
  have hker :=
    (henselFactorization_map_eq_zero_iff_coeff_mem_ker
      (IsLocalRing.residue R)
      (g0 * henselFactorization_lowPart N Q + h0 * p - fn)).1 hmapNew n
  rwa [IsLocalRing.ker_residue] at hker

theorem henselFactorization_correction_after_degree_truncation
    {R : Type*} [CommRing R] [IsLocalRing R]
    {g0 h0 fn p Q : R[X]} {m d : ℕ}
    (hgdeg : (g0.map (IsLocalRing.residue R)).natDegree = m)
    (hg : g0.map (IsLocalRing.residue R) ≠ 0)
    (hcorr :
      ∀ n : ℕ, (g0 * Q + h0 * p - fn).coeff n ∈
        IsLocalRing.maximalIdeal R)
    (hAdeg : ((fn - h0 * p).map (IsLocalRing.residue R)).natDegree ≤ d) :
    (henselFactorization_lowPart (d - m) Q).natDegree ≤ d - m ∧
      ∀ n : ℕ,
        (g0 * henselFactorization_lowPart (d - m) Q + h0 * p - fn).coeff n ∈
          IsLocalRing.maximalIdeal R := by
  exact henselFactorization_correction_after_lowPart
    (N := d - m) hcorr
    (henselFactorization_high_coeff_mem_maximalIdeal_of_correction_degree
      (g0 := g0) (h0 := h0) (fn := fn) (p := p) (Q := Q)
      (m := m) (d := d) hgdeg hg hcorr hAdeg)

theorem henselFactorization_correction_after_division_degree_truncation
    {R : Type*} [CommRing R] [IsLocalRing R]
    {a b g0 h0 fn q p : R[X]} {m d : ℕ}
    (hgdeg : (g0.map (IsLocalRing.residue R)).natDegree = m)
    (hg : g0.map (IsLocalRing.residue R) ≠ 0)
    (hbez : (a * g0 + b * h0).map (IsLocalRing.residue R) = 1)
    (hdiv : b * fn = g0 * q + p)
    (hfn : (fn.map (IsLocalRing.residue R)).natDegree ≤ d)
    (hh0 : (h0.map (IsLocalRing.residue R)).natDegree ≤ d - m)
    (hp : (p.map (IsLocalRing.residue R)).natDegree ≤ m)
    (hmd : m ≤ d) :
    (henselFactorization_lowPart (d - m) (a * fn + h0 * q)).natDegree ≤ d - m ∧
      ∀ n : ℕ,
        (g0 * henselFactorization_lowPart (d - m) (a * fn + h0 * q) +
            h0 * p - fn).coeff n ∈ IsLocalRing.maximalIdeal R := by
  have hcorr :
      ∀ n : ℕ, (g0 * (a * fn + h0 * q) + h0 * p - fn).coeff n ∈
        IsLocalRing.maximalIdeal R :=
    henselFactorization_correction_mem_maximalIdeal_after_division hbez hdiv
  have hAdeg :
      ((fn - h0 * p).map (IsLocalRing.residue R)).natDegree ≤ d :=
    henselFactorization_residue_sub_mul_natDegree_le
      (fn := fn) (h0 := h0) (P := p)
      (a := d - m) (b := m) (d := d) hfn hh0 hp (by
        rw [Nat.sub_add_cancel hmd])
  exact henselFactorization_correction_after_degree_truncation
    (g0 := g0) (h0 := h0) (fn := fn) (p := p)
    (Q := a * fn + h0 * q) (m := m) (d := d)
    hgdeg hg hcorr hAdeg

theorem henselFactorization_correction_congruence_replace_initial_factors
    {R : Type*} [CommRing R] [IsLocalRing R]
    {g0 h0 g h fn p q : R[X]}
    (hg : ∀ n : ℕ, (g - g0).coeff n ∈ IsLocalRing.maximalIdeal R)
    (hh : ∀ n : ℕ, (h - h0).coeff n ∈ IsLocalRing.maximalIdeal R)
    (hcorr :
      ∀ n : ℕ, (g0 * q + h0 * p - fn).coeff n ∈
        IsLocalRing.maximalIdeal R) :
    ∀ n : ℕ, (g * q + h * p - fn).coeff n ∈
      IsLocalRing.maximalIdeal R := by
  have hgmap : g.map (IsLocalRing.residue R) =
      g0.map (IsLocalRing.residue R) := by
    have hzero : (g - g0).map (IsLocalRing.residue R) = 0 := by
      apply (henselFactorization_map_eq_zero_iff_coeff_mem_ker
        (IsLocalRing.residue R) (g - g0)).2
      intro n
      have hmem := hg n
      rwa [IsLocalRing.ker_residue]
    have hsub :
        g.map (IsLocalRing.residue R) - g0.map (IsLocalRing.residue R) = 0 := by
      simpa [Polynomial.map_sub] using hzero
    exact sub_eq_zero.mp hsub
  have hhmap : h.map (IsLocalRing.residue R) =
      h0.map (IsLocalRing.residue R) := by
    have hzero : (h - h0).map (IsLocalRing.residue R) = 0 := by
      apply (henselFactorization_map_eq_zero_iff_coeff_mem_ker
        (IsLocalRing.residue R) (h - h0)).2
      intro n
      have hmem := hh n
      rwa [IsLocalRing.ker_residue]
    have hsub :
        h.map (IsLocalRing.residue R) - h0.map (IsLocalRing.residue R) = 0 := by
      simpa [Polynomial.map_sub] using hzero
    exact sub_eq_zero.mp hsub
  have hcorrMap :
      (g0 * q + h0 * p - fn).map (IsLocalRing.residue R) = 0 := by
    apply (henselFactorization_map_eq_zero_iff_coeff_mem_ker
      (IsLocalRing.residue R) (g0 * q + h0 * p - fn)).2
    intro n
    have hmem := hcorr n
    rwa [IsLocalRing.ker_residue]
  have hmap :
      (g * q + h * p - fn).map (IsLocalRing.residue R) = 0 := by
    calc
      (g * q + h * p - fn).map (IsLocalRing.residue R) =
          g.map (IsLocalRing.residue R) * q.map (IsLocalRing.residue R) +
            h.map (IsLocalRing.residue R) * p.map (IsLocalRing.residue R) -
              fn.map (IsLocalRing.residue R) := by
        exact henselFactorization_map_mul_add_mul_sub (IsLocalRing.residue R) g h q p fn
      _ = g0.map (IsLocalRing.residue R) * q.map (IsLocalRing.residue R) +
            h0.map (IsLocalRing.residue R) * p.map (IsLocalRing.residue R) -
              fn.map (IsLocalRing.residue R) := by
        rw [hgmap, hhmap]
      _ = (g0 * q + h0 * p - fn).map (IsLocalRing.residue R) := by
        exact (henselFactorization_map_mul_add_mul_sub (IsLocalRing.residue R) g0 h0 q p fn).symm
      _ = 0 := hcorrMap
  intro n
  have hker :=
    (henselFactorization_map_eq_zero_iff_coeff_mem_ker
      (IsLocalRing.residue R) (g * q + h * p - fn)).1 hmap n
  rwa [IsLocalRing.ker_residue] at hker

theorem henselFactorization_correction_congruence_replace_initial_factors_span_singleton
    {R : Type*} [CommRing R] {π : R}
    {g0 h0 g h fn p q : R[X]}
    (hg : ∀ n : ℕ, (g - g0).coeff n ∈ Ideal.span ({π} : Set R))
    (hh : ∀ n : ℕ, (h - h0).coeff n ∈ Ideal.span ({π} : Set R))
    (hcorr :
      ∀ n : ℕ, (g0 * q + h0 * p - fn).coeff n ∈
        Ideal.span ({π} : Set R)) :
    ∀ n : ℕ, (g * q + h * p - fn).coeff n ∈
      Ideal.span ({π} : Set R) := by
  let φ : R →+* R ⧸ Ideal.span ({π} : Set R) :=
    Ideal.Quotient.mk (Ideal.span ({π} : Set R))
  have hgmap : g.map φ = g0.map φ := by
    simpa [φ] using
      (henselFactorization_map_quotient_eq_iff_sub_coeff_mem
        (Ideal.span ({π} : Set R)) g g0).2 hg
  have hhmap : h.map φ = h0.map φ := by
    simpa [φ] using
      (henselFactorization_map_quotient_eq_iff_sub_coeff_mem
        (Ideal.span ({π} : Set R)) h h0).2 hh
  have hcorrMap : (g0 * q + h0 * p - fn).map φ = 0 := by
    simpa [φ] using
      (henselFactorization_map_quotient_eq_zero_iff_coeff_mem
        (Ideal.span ({π} : Set R)) (g0 * q + h0 * p - fn)).2 hcorr
  have hmap : (g * q + h * p - fn).map φ = 0 := by
    calc
      (g * q + h * p - fn).map φ =
          g.map φ * q.map φ + h.map φ * p.map φ - fn.map φ := by
        exact henselFactorization_map_mul_add_mul_sub φ g h q p fn
      _ = g0.map φ * q.map φ + h0.map φ * p.map φ - fn.map φ := by
        rw [hgmap, hhmap]
      _ = (g0 * q + h0 * p - fn).map φ := by
        exact (henselFactorization_map_mul_add_mul_sub φ g0 h0 q p fn).symm
      _ = 0 := hcorrMap
  intro n
  exact
    (henselFactorization_map_quotient_eq_zero_iff_coeff_mem
      (Ideal.span ({π} : Set R)) (g * q + h * p - fn)).1
      (by simpa [φ] using hmap) n

end Valuations
end AlgebraicNumberTheory

end

end Src_DotTwoTamePort055
