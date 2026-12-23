import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.PushforwardZeroMonoidal
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RingHom.FiniteType
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.CategoryTheory.Reassoc
import Mathlib.Tactic.Ext
import Mathlib.Tactic.LinearCombination

section Src_DotTwoNeronPort097

section

namespace AbelianVarieties
open IsIntegralClosure
namespace NOSProofs
namespace FiniteNormalization
open Polynomial

namespace IsIntegralClosure
namespace FiniteOfFiniteType

theorem finite_of_comp_finite_of_injective {R B T : Type*} [CommRing R] [CommRing B]
    [CommRing T] [IsNoetherianRing R] (φ : R →+* B) (g : B →+* T)
    (hg : Function.Injective g) (h : (g.comp φ).Finite) : φ.Finite := by
  let : Algebra R B := φ.toAlgebra
  let : Algebra R T := (g.comp φ).toAlgebra
  have : Module.Finite R T := h
  let g' : B →ₗ[R] T :=
    { toFun := g
      map_add' := map_add g
      map_smul' := fun r b => by
        simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul, RingHom.coe_comp,
          Function.comp_apply, RingHom.id_apply] }
  exact Module.Finite.of_injective g' hg

theorem finite_integralClosure_of_factor
    {R A L R' F' Ω : Type*} [CommRing R] [IsNoetherianRing R] [CommRing A] [Algebra R A]
    [Algebra.IsIntegral R A] [Field L] [Algebra A L] [Algebra R L] [IsScalarTower R A L]
    [CommRing R'] [IsDomain R'] [IsIntegrallyClosed R'] [IsNoetherianRing R']
    [Field F'] [Algebra R' F'] [IsFractionRing R' F'] [Field Ω] [Algebra F' Ω] [Algebra R' Ω]
    [IsScalarTower R' F' Ω] (L' : IntermediateField F' Ω) [FiniteDimensional F' L']
    [Algebra.IsSeparable F' L'] (σ : R →+* R') (hσ : σ.Finite) (ι : L →+* Ω)
    (hι : ∀ x, ι x ∈ L') (hcomm : (algebraMap R' Ω).comp σ = ι.comp (algebraMap R L)) :
    Module.Finite A (integralClosure A L) := by
  classical
  let : Algebra R' (integralClosure R' L') := (integralClosure R' L').algebra
  have : IsScalarTower R' (integralClosure R' L') L' :=
    IsScalarTower.subalgebra' R' L' L' (integralClosure R' L')
  have hC' : Module.Finite R' (integralClosure R' L') :=
    IsIntegralClosure.finite R' F' L' (integralClosure R' L')
  have hψ : ((algebraMap R' (integralClosure R' L')).comp σ).Finite :=
    RingHom.Finite.comp (RingHom.finite_algebraMap.mpr hC') hσ
  set C := integralClosure A L with hCdef
  have hint : ∀ c : C, IsIntegral R' (⟨ι (c : L), hι c⟩ : L') := by
    intro c
    obtain ⟨P, hPm, hPc⟩ := isIntegral_trans (R := R) (c : L) c.2
    have h2 : IsIntegral R' (ι (c : L)) := by
      refine ⟨P.map σ, hPm.map σ, ?_⟩
      rw [eval₂_map, hcomm, ← hom_eval₂, hPc, map_zero]
    have h3 : ((IntermediateField.val L').restrictScalars R') ⟨ι (c : L), hι c⟩ = ι (c : L) := rfl
    rw [← h3] at h2
    exact (isIntegral_algHom_iff _ Subtype.val_injective).mp h2
  let gC : C →+* integralClosure R' L' :=
    { toFun := fun c => ⟨⟨ι (c : L), hι c⟩, hint c⟩
      map_one' := by
        apply Subtype.ext; apply Subtype.ext
        change ι ((1 : C) : L) = 1
        rw [OneMemClass.coe_one, map_one]
      map_mul' := fun a b => by
        apply Subtype.ext; apply Subtype.ext
        change ι ((a * b : C) : L) = ι (a : L) * ι (b : L)
        rw [MulMemClass.coe_mul, map_mul]
      map_zero' := by
        apply Subtype.ext; apply Subtype.ext
        change ι ((0 : C) : L) = 0
        rw [ZeroMemClass.coe_zero, map_zero]
      map_add' := fun a b => by
        apply Subtype.ext; apply Subtype.ext
        change ι ((a + b : C) : L) = ι (a : L) + ι (b : L)
        rw [AddMemClass.coe_add, map_add] }
  have hgC : Function.Injective gC := by
    intro a b hab
    have h1 : ι (a : L) = ι (b : L) :=
      congrArg (fun z : integralClosure R' L' => ((z : L') : Ω)) hab
    exact Subtype.ext (ι.injective h1)
  set φ : R →+* C := (algebraMap A C).comp (algebraMap R A) with hφdef
  have hcomp : gC.comp φ = (algebraMap R' (integralClosure R' L')).comp σ := by
    refine RingHom.ext fun r => ?_
    apply Subtype.ext; apply Subtype.ext
    change ι (algebraMap A L (algebraMap R A r)) = algebraMap R' Ω (σ r)
    rw [← IsScalarTower.algebraMap_apply R A L]
    exact (congrArg (fun f : R →+* Ω => f r) hcomm).symm
  have hφ : φ.Finite := finite_of_comp_finite_of_injective φ gC hgC (hcomp ▸ hψ)
  have hAC : (algebraMap A C).Finite := RingHom.Finite.of_comp_finite hφ
  exact RingHom.finite_algebraMap.mp hAC

theorem exists_twist {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (p n : ℕ) [ExpChar k p]
    [ExpChar Ω p] [PerfectRing Ω p] {d : ℕ} (η : MvPolynomial (Fin d) k →+* Ω)
    (hη : Function.Injective η) (hηC : η.comp MvPolynomial.C = algebraMap k Ω)
    (CO : Finset k) :
    ∃ (k' : IntermediateField k Ω) (_ : FiniteDimensional k k')
      (θ : MvPolynomial (Fin d) k' →ₐ[k'] Ω)
      (σ : MvPolynomial (Fin d) k →+* MvPolynomial (Fin d) k'),
      Function.Injective θ ∧ σ.Finite ∧ θ.toRingHom.comp σ = η ∧
      ∀ f : MvPolynomial (Fin d) k, (∀ mo ∈ f.support, f.coeff mo ∈ CO) →
        (iterateFrobeniusEquiv Ω p n).symm (η f) ∈ θ.range := by
  classical
  set R := MvPolynomial (Fin d) k with hRdef
  have : ExpChar R p := inferInstance
  have hηC' : ∀ a : k, η (MvPolynomial.C a) = algebraMap k Ω a := fun a =>
    congrArg (fun f : k →+* Ω => f a) hηC
  let Φ : Ω ≃+* Ω := iterateFrobeniusEquiv Ω p n
  have hΦ : ∀ x : Ω, Φ x = x ^ p ^ n := fun x => iterateFrobeniusEquiv_def Ω p n x
  have hΦsymm : ∀ x : Ω, (Φ.symm x) ^ p ^ n = x := fun x => by
    rw [← hΦ, RingEquiv.apply_symm_apply]
  set T : Set Ω := (fun a : k => Φ.symm (algebraMap k Ω a)) '' (CO : Set k) with hTdef
  have : Finite T := (CO.finite_toSet.image _).to_subtype
  set k' : IntermediateField k Ω := IntermediateField.adjoin k T with hk'def
  have hTint : ∀ x ∈ T, IsIntegral k x := by
    rintro _ ⟨a, -, rfl⟩
    exact IsIntegral.of_pow (pow_pos (expChar_pos Ω p) n)
      (by rw [hΦsymm]; exact isIntegral_algebraMap)
  have hk'fd : FiniteDimensional k k' := IntermediateField.finiteDimensional_adjoin hTint
  have hΦadj : ∀ x : Ω, x ∈ Algebra.adjoin k T → Φ x ∈ (algebraMap k Ω).range := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨a, -, rfl⟩ := hy
      exact ⟨a, (RingEquiv.apply_symm_apply Φ _).symm⟩
    | algebraMap a => exact ⟨a ^ p ^ n, by rw [hΦ, map_pow]⟩
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz
  have hΦk' : ∀ x : k', ∃ a : k, algebraMap k Ω a = Φ (x : Ω) := by
    intro x
    have hx : (x : Ω) ∈ Algebra.adjoin k T := by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun y hy => (hTint y hy).isAlgebraic)]
      exact x.2
    exact RingHom.mem_range.mp (hΦadj _ hx)
  choose ρf hρf using hΦk'
  have hinjk : Function.Injective (algebraMap k Ω) := (algebraMap k Ω).injective
  let ρ : k' →+* k :=
    { toFun := ρf
      map_one' := hinjk (by
        rw [hρf, map_one]; change Φ ((1 : k') : Ω) = 1
        rw [OneMemClass.coe_one, map_one])
      map_mul' := fun x y => hinjk (by
        rw [hρf, map_mul, hρf, hρf]; change Φ ((x * y : k') : Ω) = _
        rw [MulMemClass.coe_mul, map_mul])
      map_zero' := hinjk (by
        rw [hρf, map_zero]; change Φ ((0 : k') : Ω) = 0
        rw [ZeroMemClass.coe_zero, map_zero])
      map_add' := fun x y => hinjk (by
        rw [hρf, map_add, hρf, hρf]; change Φ ((x + y : k') : Ω) = _
        rw [AddMemClass.coe_add, map_add]) }
  have hρ : ∀ x : k', algebraMap k Ω (ρ x) = (x : Ω) ^ p ^ n := fun x => by
    change algebraMap k Ω (ρf x) = _
    rw [hρf, hΦ]
  have : ExpChar k' p := expChar_of_injective_ringHom (algebraMap k k').injective p
  have hρ' : ∀ x : k', algebraMap k k' (ρ x) = x ^ p ^ n := by
    intro x
    apply (algebraMap k' Ω).injective
    rw [← IsScalarTower.algebraMap_apply, hρ, map_pow]
    rfl
  set R' := MvPolynomial (Fin d) k' with hR'def
  let θ : R' →ₐ[k'] Ω := MvPolynomial.aeval fun i => Φ.symm (η (MvPolynomial.X i))
  have hθC : ∀ x : k', θ (MvPolynomial.C x) = (x : Ω) := fun x => by
    change θ (algebraMap k' R' x) = _
    rw [θ.commutes]; rfl
  have hθX : ∀ i, θ (MvPolynomial.X i) = Φ.symm (η (MvPolynomial.X i)) := fun i =>
    MvPolynomial.aeval_X _ i
  have hΦθ : Φ.toRingHom.comp θ.toRingHom = η.comp (MvPolynomial.map ρ) := by
    refine MvPolynomial.ringHom_ext (fun x => ?_) (fun i => ?_)
    · change Φ (θ (MvPolynomial.C x)) = η (MvPolynomial.map ρ (MvPolynomial.C x))
      rw [hθC, MvPolynomial.map_C, hΦ, ← hρ, hηC']
    · change Φ (θ (MvPolynomial.X i)) = η (MvPolynomial.map ρ (MvPolynomial.X i))
      rw [hθX, MvPolynomial.map_X, RingEquiv.apply_symm_apply]
  have hθinj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    have h1 : η (MvPolynomial.map ρ P) = 0 := by
      have := congrArg (fun f : R' →+* Ω => f P) hΦθ
      simp only [RingHom.coe_comp, Function.comp_apply] at this
      rw [← this]
      change Φ (θ P) = 0
      rw [hP, map_zero]
    have h2 : MvPolynomial.map ρ P = 0 := hη (by rw [h1, map_zero])
    exact MvPolynomial.map_injective ρ ρ.injective (by rw [h2, map_zero])
  let σ : R →+* R' :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap k k')) fun i => MvPolynomial.X i ^ p ^ n
  have hσC : ∀ a : k, σ (MvPolynomial.C a) = MvPolynomial.C (algebraMap k k' a) := fun a => by
    change MvPolynomial.eval₂ _ _ (MvPolynomial.C a) = _
    rw [MvPolynomial.eval₂_C, RingHom.coe_comp, Function.comp_apply]
  have hσX : ∀ i, σ (MvPolynomial.X i) = MvPolynomial.X i ^ p ^ n := fun i => by
    change MvPolynomial.eval₂ _ _ (MvPolynomial.X i) = _
    rw [MvPolynomial.eval₂_X]
  have hθσ : θ.toRingHom.comp σ = η := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · change θ (σ (MvPolynomial.C a)) = η (MvPolynomial.C a)
      rw [hσC, hθC, hηC']
      rfl
    · change θ (σ (MvPolynomial.X i)) = η (MvPolynomial.X i)
      rw [hσX, map_pow, hθX, hΦsymm]
  have hσρ : ∀ P : R', σ (MvPolynomial.map ρ P) = P ^ p ^ n := by
    intro P
    have : σ.comp (MvPolynomial.map ρ) = iterateFrobenius R' p n := by
      refine MvPolynomial.ringHom_ext (fun x => ?_) (fun i => ?_)
      · change σ (MvPolynomial.map ρ (MvPolynomial.C x)) = (MvPolynomial.C x) ^ p ^ n
        rw [MvPolynomial.map_C, hσC, hρ', MvPolynomial.C_pow]
      · change σ (MvPolynomial.map ρ (MvPolynomial.X i)) = (MvPolynomial.X i) ^ p ^ n
        rw [MvPolynomial.map_X, hσX]
    have h := congrArg (fun f : R' →+* R' => f P) this
    simpa only [RingHom.coe_comp, Function.comp_apply, iterateFrobenius_def] using h
  have hσfin : σ.Finite := by
    have hFT : σ.FiniteType := by
      have hcomp : σ.comp (algebraMap k R) = algebraMap k R' := by
        refine RingHom.ext fun a => ?_
        change σ (MvPolynomial.C a) = MvPolynomial.C (algebraMap k k' a)
        exact hσC a
      have : Algebra.FiniteType k k' := inferInstance
      have : Algebra.FiniteType k R' :=
        Algebra.FiniteType.trans (S := k') inferInstance inferInstance
      have h1 : (algebraMap k R').FiniteType := RingHom.finiteType_algebraMap.mpr ‹_›
      rw [← hcomp] at h1
      exact h1.of_comp_finiteType
    have hI : σ.IsIntegral := by
      intro P
      refine ⟨X ^ (p ^ n) - Polynomial.C (MvPolynomial.map ρ P),
        monic_X_pow_sub_C _ (pow_ne_zero n (expChar_pos R p).ne'), ?_⟩
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C, hσρ, sub_self]
    exact hI.to_finite hFT
  have hcoef : ∀ f : R, (∀ mo ∈ f.support, f.coeff mo ∈ CO) →
      Φ.symm (η f) ∈ θ.range := by
    intro f hf
    have h1 : η f = MvPolynomial.eval₂ (algebraMap k Ω) (fun i => η (MvPolynomial.X i)) f := by
      have : η = MvPolynomial.eval₂Hom (algebraMap k Ω) (fun i => η (MvPolynomial.X i)) := by
        refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
        · rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, hηC']
        · rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      exact congrArg (fun φ : R →+* Ω => φ f) this
    rw [h1, ← RingEquiv.coe_toRingHom Φ.symm, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_eq]
    refine Subalgebra.sum_mem _ fun mo hmo => Subalgebra.mul_mem _ ?_ ?_
    · have hc : f.coeff mo ∈ CO := hf mo hmo
      have hT : Φ.symm (algebraMap k Ω (f.coeff mo)) ∈ T := ⟨_, hc, rfl⟩
      have hk' : Φ.symm (algebraMap k Ω (f.coeff mo)) ∈ k' :=
        IntermediateField.subset_adjoin k T hT
      refine (AlgHom.mem_range θ).mpr ⟨MvPolynomial.C ⟨_, hk'⟩, ?_⟩
      rw [hθC]
      rfl
    · refine Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ ?_ _
      exact (AlgHom.mem_range θ).mpr ⟨MvPolynomial.X i, by rw [hθX]; rfl⟩
  exact ⟨k', hk'fd, θ, σ, hθinj, hσfin, hθσ, hcoef⟩

theorem isIntegrallyClosed_mvPolynomial (K : Type*) [Field K] (d : ℕ) :
    IsIntegrallyClosed (MvPolynomial (Fin d) K) := inferInstance

theorem isNoetherianRing_mvPolynomial (K : Type*) [Field K] (d : ℕ) :
    IsNoetherianRing (MvPolynomial (Fin d) K) := inferInstance

theorem finite_integralClosure (k A K L : Type*) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] :
    Module.Finite A (integralClosure A L) := by
  classical
  obtain ⟨p, hp⟩ := ExpChar.exists k
  have : ExpChar k p := hp
  have hkA : Function.Injective (algebraMap k A) := (algebraMap k A).injective
  have : ExpChar A p := expChar_of_injective_ringHom hkA p
  have hAL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  have : ExpChar L p := expChar_of_injective_ringHom hAL p
  let : Algebra k L := ((algebraMap A L).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨d, g, hg, hgfin⟩ := exists_finite_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin d) k) A := g.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin d) k) A := hgfin
  set R := MvPolynomial (Fin d) k with hRdef
  have hRA : Function.Injective (algebraMap R A) := hg
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq (fun c => (g.commutes c).symm)
  let : Algebra R K := ((algebraMap A K).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : Algebra R L := ((algebraMap A L).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq (fun r => by
    change algebraMap A L (algebraMap R A r) = algebraMap K L (algebraMap A K (algebraMap R A r))
    exact IsScalarTower.algebraMap_apply A K L _)
  have : IsScalarTower k R L := IsScalarTower.of_algebraMap_eq (fun c => by
    change algebraMap A L (algebraMap k A c) = algebraMap A L (algebraMap R A (algebraMap k R c))
    rw [← IsScalarTower.algebraMap_apply k R A])
  have hRK : Function.Injective (algebraMap R K) := (IsFractionRing.injective A K).comp hRA
  have hRL : Function.Injective (algebraMap R L) := hAL.comp hRA
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hRA
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr hRK
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr hRL
  have : ExpChar R p := inferInstance
  have : IsNoetherianRing R := inferInstance
  let : Algebra (FractionRing R) K := FractionRing.liftAlgebra R K
  have : IsScalarTower R (FractionRing R) K := FractionRing.isScalarTower_liftAlgebra R K
  let : Algebra (FractionRing R) L :=
    ((algebraMap K L).comp (algebraMap (FractionRing R) K)).toAlgebra
  have : IsScalarTower (FractionRing R) K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R (FractionRing R) L := IsScalarTower.of_algebraMap_eq (fun r => by
    change algebraMap R L r = algebraMap K L (algebraMap (FractionRing R) K (algebraMap R _ r))
    rw [← IsScalarTower.algebraMap_apply R (FractionRing R) K,
      ← IsScalarTower.algebraMap_apply R K L])
  set F := FractionRing R with hFdef
  have : ExpChar F p := expChar_of_injective_ringHom (IsFractionRing.injective R F) p
  have : Algebra.IsAlgebraic R A := Algebra.IsIntegral.isAlgebraic
  have : Module.Finite F K := Module.Finite.of_isLocalization R A (nonZeroDivisors R)
  have : Module.Finite F L := Module.Finite.trans K L
  set Ls : IntermediateField F L := separableClosure F L with hLsdef
  have : ExpChar Ls p := expChar_of_injective_ringHom (algebraMap F Ls).injective p
  have : IsPurelyInseparable Ls L := separableClosure.isPurelyInseparable F L
  set n := IsPurelyInseparable.exponent Ls L with hndef
  have hpow : ∀ x : L, x ^ p ^ n ∈ Ls := fun x => by
    obtain ⟨y, hy⟩ := IsPurelyInseparable.exponent_def' Ls (L := L) p x
    rw [← hy]; exact y.2
  set m := Module.finrank F L with hmdef
  let b : Module.Basis (Fin m) F L := Module.finBasis F L
  set S : Fin m → F[X] := fun j => minpoly F ((b j) ^ p ^ n) with hSdef
  have hSsep : ∀ j, (S j).Separable := fun j => mem_separableClosure_iff.mp (hpow (b j))
  have hSmonic : ∀ j, (S j).Monic := fun j =>
    minpoly.monic (Algebra.IsIntegral.isIntegral ((b j) ^ p ^ n))
  have hfrac : ∀ (j : Fin m) (i : ℕ), ∃ z : R × (nonZeroDivisors R),
      (S j).coeff i * algebraMap R F z.2 = algebraMap R F z.1 :=
    fun j i => IsLocalization.surj (nonZeroDivisors R) ((S j).coeff i)
  choose nd hnd using hfrac
  set CO : Finset k := (Finset.univ : Finset (Fin m)).biUnion fun j =>
    (Finset.range ((S j).natDegree + 1)).biUnion fun i =>
      ((nd j i).1).coeffs ∪ ((nd j i).2 : R).coeffs with hCOdef
  have hCOnum : ∀ (j : Fin m) (i : ℕ), i ≤ (S j).natDegree →
      ∀ mo ∈ ((nd j i).1).support, (nd j i).1.coeff mo ∈ CO := by
    intro j i hi mo hmo
    rw [hCOdef, Finset.mem_biUnion]
    refine ⟨j, Finset.mem_univ j, Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩⟩
    exact Finset.mem_union_left _ (MvPolynomial.mem_coeffs_iff.mpr ⟨mo, hmo, rfl⟩)
  have hCOden : ∀ (j : Fin m) (i : ℕ), i ≤ (S j).natDegree →
      ∀ mo ∈ ((nd j i).2 : R).support, ((nd j i).2 : R).coeff mo ∈ CO := by
    intro j i hi mo hmo
    rw [hCOdef, Finset.mem_biUnion]
    refine ⟨j, Finset.mem_univ j, Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩⟩
    exact Finset.mem_union_right _ (MvPolynomial.mem_coeffs_iff.mpr ⟨mo, hmo, rfl⟩)
  let Ω := AlgebraicClosure L
  have : ExpChar Ω p := expChar_of_injective_ringHom (algebraMap L Ω).injective p
  let Φ : Ω ≃+* Ω := iterateFrobeniusEquiv Ω p n
  have hΦ : ∀ x : Ω, Φ x = x ^ p ^ n := fun x => iterateFrobeniusEquiv_def Ω p n x
  have hRΩ : algebraMap R Ω = (algebraMap L Ω).comp (algebraMap R L) :=
    IsScalarTower.algebraMap_eq R L Ω
  have hηinj : Function.Injective (algebraMap R Ω) := by
    rw [hRΩ]; exact (algebraMap L Ω).injective.comp hRL
  have : FaithfulSMul R Ω := (faithfulSMul_iff_algebraMap_injective R Ω).mpr hηinj
  have hηC : (algebraMap R Ω).comp MvPolynomial.C = algebraMap k Ω := by
    refine RingHom.ext fun a => ?_
    change algebraMap R Ω (algebraMap k R a) = algebraMap k Ω a
    rw [← IsScalarTower.algebraMap_apply]
  obtain ⟨k', hk'fd, θ, σ, hθinj, hσfin, hθσ, hcoef⟩ :=
    exists_twist (k := k) (Ω := Ω) p n (algebraMap R Ω) hηinj hηC CO
  have hθσ' : ∀ r : R, θ (σ r) = algebraMap R Ω r := fun r =>
    congrArg (fun f : R →+* Ω => f r) hθσ
  set R' := MvPolynomial (Fin d) k' with hR'def
  have : IsNoetherianRing R' := isNoetherianRing_mvPolynomial k' d
  have : IsIntegrallyClosed R' := isIntegrallyClosed_mvPolynomial k' d
  let : Algebra R' Ω := θ.toRingHom.toAlgebra
  have hR'Ω : ∀ P : R', algebraMap R' Ω P = θ P := fun _ => rfl
  have : FaithfulSMul R' Ω := (faithfulSMul_iff_algebraMap_injective R' Ω).mpr hθinj
  let : Algebra (FractionRing R') Ω := FractionRing.liftAlgebra R' Ω
  have : IsScalarTower R' (FractionRing R') Ω := FractionRing.isScalarTower_liftAlgebra R' Ω
  set F' := FractionRing R' with hF'def
  have hθrange : ∀ x : Ω, x ∈ θ.range → x ∈ (algebraMap F' Ω).fieldRange := by
    rintro _ ⟨P, rfl⟩
    refine ⟨algebraMap R' F' P, ?_⟩
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  have hlift : ∀ j : Fin m, ∃ Q : F'[X],
      Q.map (algebraMap F' Ω) = ((S j).map (algebraMap F Ω)).map Φ.symm.toRingHom := by
    intro j
    rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    by_cases hci : (S j).coeff i = 0
    · rw [hci, map_zero, map_zero]; exact ⟨0, map_zero _⟩
    have hi : i ≤ (S j).natDegree := Polynomial.le_natDegree_of_ne_zero hci
    have hden : algebraMap R Ω ((nd j i).2 : R) ≠ 0 := fun h0 =>
      nonZeroDivisors.ne_zero ((nd j i).2).2 (hηinj (by rw [h0, map_zero]))
    have hc : algebraMap F Ω ((S j).coeff i) =
        algebraMap R Ω (nd j i).1 / algebraMap R Ω ((nd j i).2 : R) := by
      rw [eq_div_iff hden, IsScalarTower.algebraMap_apply R F Ω, IsScalarTower.algebraMap_apply R F
          Ω,
        ← map_mul, hnd]
    change Φ.symm (algebraMap F Ω ((S j).coeff i)) ∈ Set.range (algebraMap F' Ω)
    rw [hc, map_div₀]
    exact (algebraMap F' Ω).fieldRange.div_mem (hθrange _ (hcoef _ (hCOnum j i hi)))
      (hθrange _ (hcoef _ (hCOden j i hi)))
  choose Q hQ using hlift
  have hbroot : ∀ j, Polynomial.aeval (algebraMap L Ω (b j)) (Q j) = 0 := by
    intro j
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hQ, Polynomial.eval_map]
    have h1 : algebraMap L Ω (b j) = Φ.symm.toRingHom (Φ (algebraMap L Ω (b j))) :=
      (RingEquiv.symm_apply_apply Φ _).symm
    rw [h1, Polynomial.eval₂_at_apply, Polynomial.eval_map, hΦ, ← map_pow,
      IsScalarTower.algebraMap_eq F L Ω, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
      minpoly.aeval, map_zero, map_zero]
  have hQne : ∀ j, Q j ≠ 0 := by
    intro j hQ0
    have := hQ j
    rw [hQ0, Polynomial.map_zero] at this
    exact (Polynomial.map_ne_zero (Polynomial.map_ne_zero (hSmonic j).ne_zero)) this.symm
  have hQsep : ∀ j, (Q j).Separable := by
    intro j
    rw [← Polynomial.separable_map (algebraMap F' Ω), hQ, Polynomial.separable_map,
      Polynomial.separable_map]
    exact hSsep j
  have hbint : ∀ j, IsIntegral F' (algebraMap L Ω (b j)) := fun j => by
    have ha : IsAlgebraic F' (algebraMap L Ω (b j)) := ⟨Q j, hQne j, hbroot j⟩
    exact ha.isIntegral
  have hbsep : ∀ j, IsSeparable F' (algebraMap L Ω (b j)) := fun j =>
    (hQsep j).of_dvd (minpoly.dvd F' _ (hbroot j))
  set BΩ : Set Ω := Set.range fun j : Fin m => algebraMap L Ω (b j) with hBΩdef
  have : Finite BΩ := Set.finite_range _ |>.to_subtype
  set L' : IntermediateField F' Ω := IntermediateField.adjoin F' BΩ with hL'def
  have : FiniteDimensional F' L' := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨j, rfl⟩; exact hbint j)
  have : Algebra.IsSeparable F' L' :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable F' Ω).mpr
      (by rintro _ ⟨j, rfl⟩; exact hbsep j)
  have hFΩ : ∀ z : F, algebraMap F Ω z ∈ L' := by
    intro z
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      ← hθσ' a, ← hθσ' s, ← hR'Ω, ← hR'Ω, IsScalarTower.algebraMap_apply R' F' Ω,
      IsScalarTower.algebraMap_apply R' F' Ω]
    exact div_mem (L'.algebraMap_mem _) (L'.algebraMap_mem _)
  have hLΩ : ∀ x : L, algebraMap L Ω x ∈ L' := by
    intro x
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact mul_mem (hFΩ _) (IntermediateField.subset_adjoin F' BΩ ⟨j, rfl⟩)
  have hcomm : (algebraMap R' Ω).comp σ = (algebraMap L Ω).comp (algebraMap R L) := by
    rw [← hRΩ]
    exact hθσ
  exact finite_integralClosure_of_factor (R := R) (A := A) (L := L) (R' := R') (F' := F')
    (Ω := Ω) L' σ hσfin (algebraMap L Ω) hLΩ hcomm

end IsIntegralClosure.FiniteOfFiniteType

end FiniteNormalization
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.FiniteNormalization
open Polynomial
theorem IsIntegralClosure.finite_of_finiteType
    (k A K L C : Type*) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L]
    [CommRing C] [Algebra C L] [Algebra A C] [IsScalarTower A C L] [IsIntegralClosure C A L] :
    Module.Finite A C := by
  have : Module.Finite A (integralClosure A L) :=
    IsIntegralClosure.FiniteOfFiniteType.finite_integralClosure k A K L
  exact Module.Finite.equiv
    (IsIntegralClosure.equiv A (integralClosure A L) L C).toLinearEquiv
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace GenericFiniteness
universe u

namespace GFRingGC7

open Polynomial
open TensorProduct

theorem isIntegral_of_isLocalRing_of_forall_isNilpotent
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing R]
    [Algebra.QuasiFinite R S]
    (h : ∀ x ∈ IsLocalRing.maximalIdeal R, IsNilpotent x) : Algebra.IsIntegral R S := by
  classical
  set I : Ideal S := (IsLocalRing.maximalIdeal R).map (algebraMap R S) with hI
  let e : (IsLocalRing.maximalIdeal R).Fiber S ≃ₐ[R] S ⧸ I :=
    (Algebra.TensorProduct.congr (.symm <| .ofBijective _
      (Ideal.bijective_algebraMap_quotient_residueField (IsLocalRing.maximalIdeal R))) .refl).trans
          <|
    (Algebra.TensorProduct.comm _ _ _).trans
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot S (IsLocalRing.maximalIdeal
        R)).symm.restrictScalars R)
  have : Module.Finite R (S ⧸ I) :=
    have : Module.Finite R ((IsLocalRing.maximalIdeal R).Fiber S) :=
      .trans (IsLocalRing.maximalIdeal R).ResidueField _
    .of_surjective e.toLinearMap e.surjective
  have hInil : I ≤ nilradical S := by
    rw [hI, Ideal.map_le_iff_le_comap]
    intro x hx
    exact mem_nilradical.mpr ((h x hx).map (algebraMap R S))
  refine ⟨fun x => ?_⟩
  obtain ⟨F, hFm, hF⟩ : IsIntegral R (Ideal.Quotient.mkₐ R I x) := Algebra.IsIntegral.isIntegral _
  have hx : aeval x F ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk R, ← aeval_algHom_apply,
      aeval_def]
    exact hF
  obtain ⟨n, hn⟩ := mem_nilradical.mp (hInil hx)
  exact ⟨F ^ n, hFm.pow n, by rw [← aeval_def, map_pow, hn]⟩

theorem exists_not_mem_isIntegral_smul
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra.QuasiFinite R A]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) (a : A) :
    ∃ t : R, t ∉ p ∧ IsIntegral R (t • a) := by
  classical
  have hpI : p.IsPrime := hp.1.1
  let Rp := Localization.AtPrime p
  let S := Rp ⊗[R] A
  have hnil : ∀ x ∈ IsLocalRing.maximalIdeal Rp, IsNilpotent x := by
    intro x hx
    have hrad := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (A := Rp) p ⊥ hp
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p Rp, ← hrad, Ideal.map_bot,
      Ideal.mem_radical_iff] at hx
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, Ideal.mem_bot.mp hn⟩
  have : Algebra.IsIntegral Rp S := isIntegral_of_isLocalRing_of_forall_isNilpotent hnil
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl
    (Rₘ := Rp) ((1 : Rp) ⊗ₜ[R] a : S) (Algebra.IsIntegral.isIntegral _)
  obtain ⟨G, hGm, hG⟩ := hm
  have h1 : (m • ((1 : Rp) ⊗ₜ[R] a) : S) = Algebra.TensorProduct.includeRight ((m : R) • a) := by
    rw [Algebra.TensorProduct.includeRight_apply, Submonoid.smul_def, TensorProduct.tmul_smul]
  have h2 : (TensorProduct.mk R Rp A 1) (aeval ((m : R) • a) G) = 0 := by
    rw [TensorProduct.mk_apply, ← Algebra.TensorProduct.includeRight_apply, ← aeval_algHom_apply,
      ← h1, aeval_def]
    exact hG
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff p.primeCompl (TensorProduct.mk R Rp A 1)).mp h2
  refine ⟨s * m, fun h => (hpI.mem_or_mem h).elim s.2 m.2, ?_⟩
  have h3 : aeval ((m : R) • a) (C (s : R) * G) = 0 := by
    rw [map_mul, aeval_C, ← Algebra.smul_def, ← Submonoid.smul_def]
    exact hs
  have := isIntegral_leadingCoeff_smul (C (s : R) * G) ((m : R) • a) h3
  rwa [leadingCoeff_mul_monic hGm, leadingCoeff_C, smul_smul] at this

theorem finite_awayMap_of_forall_isIntegral_smul
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (gens : Finset A) (hgens : Algebra.adjoin R (gens : Set A) = ⊤)
    (t : A → R) (ht : ∀ a ∈ gens, IsIntegral R (t a • a)) :
    (Localization.awayMap (algebraMap R A) (∏ a ∈ gens, t a)).Finite := by
  classical
  set r : R := ∏ a ∈ gens, t a with hr
  let Rr := Localization.Away r
  let Ar := Localization.Away (algebraMap R A r)
  let φ : Rr →+* Ar := Localization.awayMap (algebraMap R A) r
  let : Algebra Rr Ar := φ.toAlgebra
  have : IsScalarTower R Rr Ar := IsScalarTower.of_algebraMap_eq fun x => by
    rw [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply R A Ar]
    exact (IsLocalization.map_eq _ x).symm
  have : Algebra.FiniteType R A := ⟨⟨gens, hgens⟩⟩
  have hft : φ.FiniteType :=
    RingHom.localization_away_map_finiteType R A Rr Ar (algebraMap R A) r
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  let ψ : A →ₐ[R] Ar := IsScalarTower.toAlgHom R A Ar
  have hr_unit : IsUnit (algebraMap R Rr r) := IsLocalization.Away.algebraMap_isUnit r
  have hgen : ∀ a ∈ gens, IsIntegral Rr (ψ a) := by
    intro a ha
    have hu : IsUnit (algebraMap R Rr (t a)) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem t ha)) hr_unit
    obtain ⟨u, hu'⟩ := hu
    have h1 : IsIntegral Rr (algebraMap Rr Ar (algebraMap R Rr (t a)) * ψ a) := by
      have := (ht a ha).map ψ
      rw [map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply R Rr Ar] at this
      exact this.tower_top
    have h2 : ψ a = algebraMap Rr Ar ↑u⁻¹ * (algebraMap Rr Ar (algebraMap R Rr (t a)) * ψ a) := by
      rw [← mul_assoc, ← map_mul, ← hu', Units.inv_mul, map_one, one_mul]
    rw [h2]
    exact isIntegral_algebraMap.mul h1
  have hA : ∀ a : A, IsIntegral Rr (ψ a) := by
    have hle : Algebra.adjoin R (ψ '' (gens : Set A)) ≤
        (integralClosure Rr Ar).restrictScalars R := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨a, ha, rfl⟩
      exact (Subalgebra.mem_restrictScalars R).mpr (hgen a ha)
    intro a
    have ha : ψ a ∈ Algebra.adjoin R (ψ '' (gens : Set A)) := by
      rw [← AlgHom.map_adjoin, hgens]
      exact Subalgebra.mem_map.mpr ⟨a, Algebra.mem_top, rfl⟩
    exact (Subalgebra.mem_restrictScalars R).mp (hle ha)
  have hint : φ.IsIntegral := by
    intro x
    change IsIntegral Rr x
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (algebraMap R A r)) x
    change IsIntegral Rr (IsLocalization.mk' Ar a s)
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
    have hu : IsUnit (algebraMap R Rr (r ^ n)) := by rw [map_pow]; exact hr_unit.pow n
    obtain ⟨u, hu'⟩ := hu
    have hx : IsLocalization.mk' Ar a s * algebraMap Rr Ar ↑u = ψ a := by
      rw [hu', ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R A Ar, map_pow, hn]
      exact IsLocalization.mk'_spec Ar a s
    have key : IsIntegral Rr (IsLocalization.mk' Ar a s * algebraMap Rr Ar ↑u) := by
      rw [hx]; exact hA a
    have : IsLocalization.mk' Ar a s =
        algebraMap Rr Ar ↑u⁻¹ * (IsLocalization.mk' Ar a s * algebraMap Rr Ar ↑u) := by
      rw [mul_comm (IsLocalization.mk' Ar a s), ← mul_assoc, ← map_mul, Units.inv_mul, map_one,
        one_mul]
    rw [this]
    exact isIntegral_algebraMap.mul key
  exact hint.to_finite hft

end GFRingGC7

end GenericFiniteness
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.GenericFiniteness
universe u
theorem Algebra.QuasiFinite.exists_not_mem_finite_awayMap_of_mem_minimalPrimes
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
        [Algebra.QuasiFinite R A]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) :
    ∃ r : R, r ∉ p ∧ (Localization.awayMap (algebraMap R A) r).Finite := by
  classical
  have hpI : p.IsPrime := hp.1.1
  obtain ⟨gens, hgens⟩ := ‹Algebra.FiniteType R A›
  choose t ht hti using fun a : A => GFRingGC7.exists_not_mem_isIntegral_smul p hp a
  refine ⟨∏ a ∈ gens, t a, ?_, GFRingGC7.finite_awayMap_of_forall_isIntegral_smul gens hgens t
    fun a _ => hti a⟩
  rw [hpI.prod_mem_iff]
  rintro ⟨a, -, ha⟩
  exact ht a ha
end
end

end Src_DotTwoNeronPort097

section Src_DotTwoNeronPort131

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace Module_flat_of_comap_maximalIdeal_rTensor_injective

open TensorProduct LinearMap

noncomputable section

namespace LocalFlatnessCriterionAtPrime

universe u v

def FreeCover (R : Type u) [CommRing R] (X : Type*) : Type _ := X →₀ R

namespace FreeCover

variable (R : Type u) [CommRing R] (X : Type*)

scoped instance : AddCommGroup (FreeCover R X) := inferInstanceAs (AddCommGroup (X →₀ R))
scoped instance : Module R (FreeCover R X) := inferInstanceAs (Module R (X →₀ R))

def equiv : FreeCover R X ≃ₗ[R] (X →₀ R) := LinearEquiv.refl R _

end FreeCover

open scoped FreeCover

section KernelTransfer

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

theorem lTensor_injective_of_cover
    {N₁ N₂ G L K : Type*} [AddCommGroup N₁] [AddCommGroup N₂] [Module R N₁] [Module R N₂]
    [AddCommGroup G] [AddCommGroup L] [Module R G] [Module R L] [AddCommGroup K] [Module R K]
    {f : N₁ →ₗ[R] N₂} {v : G →ₗ[R] N₂} {i : L →ₗ[R] G} {u : L →ₗ[R] N₁}
    {k : K →ₗ[R] G} {ι' : K →ₗ[R] L}
    (hv : Function.Surjective v) (hu : Function.Surjective u)
    (hcomm : v ∘ₗ i = f ∘ₗ u) (hk : Function.Exact k v)
    (h1 : i ∘ₗ ι' = k) (h2 : u ∘ₗ ι' = 0)
    (hi : Function.Injective (i.lTensor M)) :
    Function.Injective (f.lTensor M) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective M hu x
  have hy : (v.lTensor M) ((i.lTensor M) y) = 0 := by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hcomm, LinearMap.lTensor_comp,
      LinearMap.comp_apply, hx]
  have hex := lTensor_exact M hk hv
  obtain ⟨w, hw⟩ := (hex _).mp hy
  have hzero : (i.lTensor M) (y - (ι'.lTensor M) w) = 0 := by
    rw [map_sub, ← LinearMap.comp_apply (f := i.lTensor M), ← LinearMap.lTensor_comp, h1, hw,
      sub_self]
  have hy0 : y - (ι'.lTensor M) w = 0 := hi (by rw [hzero, map_zero])
  have : y = (ι'.lTensor M) w := by rwa [sub_eq_zero] at hy0
  rw [this, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h2, LinearMap.lTensor_zero,
    LinearMap.zero_apply]

def cover (N₂ : Type*) [AddCommGroup N₂] [Module R N₂] :
    FreeCover R N₂ →ₗ[R] N₂ :=
  Finsupp.linearCombination R (id : N₂ → N₂) ∘ₗ (FreeCover.equiv R N₂).toLinearMap

theorem cover_surjective (N₂ : Type*) [AddCommGroup N₂] [Module R N₂] :
    Function.Surjective (cover (R := R) N₂) :=
  (Finsupp.linearCombination_id_surjective R N₂).comp (FreeCover.equiv R N₂).surjective

theorem lTensor_injective_of_comap_cover
    {N₁ N₂ : Type*} [AddCommGroup N₁] [AddCommGroup N₂] [Module R N₁] [Module R N₂]
    (f : N₁ →ₗ[R] N₂) (_hf : Function.Injective f)
    (_hL : Function.Injective
      (((LinearMap.range f).comap (cover (R := R) N₂)).subtype.lTensor M)) :
    Function.Injective (f.lTensor M) := by
  classical
  set v := cover (R := R) N₂ with hv_def
  set L := (LinearMap.range f).comap v with hL_def
  have hv : Function.Surjective v := cover_surjective N₂
  let e := LinearEquiv.ofInjective f _hf
  have he : ∀ y : LinearMap.range f, f (e.symm y) = y := fun y => by
    have := LinearEquiv.ofInjective_apply f (h := _hf) (e.symm y)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm
  let u₀ : L →ₗ[R] LinearMap.range f :=
    LinearMap.codRestrict (LinearMap.range f) (v.domRestrict L) (fun l => l.2)
  let u : L →ₗ[R] N₁ := e.symm.toLinearMap ∘ₗ u₀
  have hu_apply : ∀ l : L, f (u l) = v l := fun l => by
    change f (e.symm (u₀ l)) = v l
    rw [he]
    rfl
  have hcomm : v ∘ₗ L.subtype = f ∘ₗ u := by
    ext l
    simp [hu_apply]
  have hu : Function.Surjective u := by
    intro n
    obtain ⟨g, hg⟩ := hv (f n)
    refine ⟨⟨g, ?_⟩, _hf ?_⟩
    · change v g ∈ LinearMap.range f
      exact ⟨n, hg.symm⟩
    · rw [hu_apply]
      exact hg
  have hker : LinearMap.ker v ≤ L := by
    intro g hg
    change v g ∈ LinearMap.range f
    rw [LinearMap.mem_ker] at hg
    rw [hg]
    exact zero_mem _
  refine lTensor_injective_of_cover (M := M) (G := FreeCover R N₂) (L := L)
    (K := LinearMap.ker v)
    (f := f) (v := v) (i := L.subtype) (u := u)
    (k := (LinearMap.ker v).subtype) (ι' := Submodule.inclusion hker) hv hu hcomm
    (LinearMap.exact_subtype_ker_map v) ?_ ?_ _hL
  · ext; rfl
  · ext g
    apply _hf
    rw [LinearMap.comp_apply, hu_apply]
    have : v g = 0 := g.2
    simp only [Submodule.coe_inclusion, this, LinearMap.zero_apply, map_zero]

theorem lTensor_mapRange_injective (I : Ideal R)
    (hI : Function.Injective (I.subtype.lTensor M)) (ι : Type*) :
    Function.Injective
      ((Finsupp.mapRange.linearMap (α := ι) I.subtype).lTensor M) := by
  classical
  let e₁ := TensorProduct.finsuppRight R R M I ι
  let e₂ := TensorProduct.finsuppRight R R M R ι
  have key : ∀ x, e₂ (((Finsupp.mapRange.linearMap (α := ι) I.subtype).lTensor M) x) =
      Finsupp.mapRange.linearMap (I.subtype.lTensor M) (e₁ x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul m z =>
      ext i
      simp [e₁, e₂, TensorProduct.finsuppRight_apply_tmul_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  intro x y hxy
  have := congrArg e₂ hxy
  rw [key, key] at this
  have h2 : e₁ x = e₁ y :=
    Finsupp.mapRange_injective _ (map_zero _) hI this
  exact e₁.injective h2

variable (R M) in

def TorVanish (N : Type u) [AddCommGroup N] [Module R N] : Prop :=
  ∀ ⦃N₁ N₂ : Type u⦄ [AddCommGroup N₁] [AddCommGroup N₂] [Module R N₁] [Module R N₂]
    (f : N₁ →ₗ[R] N₂) (g : N₂ →ₗ[R] N),
    Function.Injective f → Function.Surjective g → Function.Exact f g →
    Function.Injective (f.lTensor M)

theorem torVanish_of_torsion (I : Ideal R)
    (hsplit : ∀ ⦃Q₁ Q₂ : Type u⦄ [AddCommGroup Q₁] [AddCommGroup Q₂] [Module R Q₁]
      [Module R Q₂] (g : Q₁ →ₗ[R] Q₂), Function.Injective g →
      Module.IsTorsionBySet R Q₁ I → Module.IsTorsionBySet R Q₂ I →
      Function.Injective (g.lTensor M))
    (hI : Function.Injective (I.subtype.lTensor M))
    {N : Type u} [AddCommGroup N] [Module R N] (hN : Module.IsTorsionBySet R N I) :
    TorVanish R M N := by
  classical
  intro N₁ N₂ _ _ _ _ f g hf hg hfg
  apply lTensor_injective_of_comap_cover f hf
  set v := cover (R := R) N₂
  set L := (LinearMap.range f).comap v
  let e := FreeCover.equiv R N₂
  let mr : (N₂ →₀ I) →ₗ[R] (N₂ →₀ R) := Finsupp.mapRange.linearMap I.subtype
  let κ : (N₂ →₀ I) →ₗ[R] FreeCover R N₂ := e.symm.toLinearMap ∘ₗ mr
  have hκv : ∀ z, v (κ z) ∈ LinearMap.range f := by
    intro z
    rw [← hfg.linearMap_ker_eq]
    rw [LinearMap.mem_ker]
    have : v (κ z) = Finsupp.linearCombination R (id : N₂ → N₂) (mr z) := by
      change Finsupp.linearCombination R (id : N₂ → N₂) (e (e.symm (mr z))) = _
      rw [LinearEquiv.apply_symm_apply]
    rw [this]
    simp only [mr, Finsupp.mapRange.linearMap_apply, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_mapRange_index (f := I.subtype) (g := z)
      (h := fun (i : N₂) (a : R) ↦ a • id i)
      (fun i ↦ zero_smul R (id i))]
    rw [map_finsuppSum]
    apply Finset.sum_eq_zero
    intro n _
    simp only [id_eq, Submodule.coe_subtype, map_smul]
    exact hN (a := ⟨_, (z n).2⟩)
  let κ' : (N₂ →₀ I) →ₗ[R] L := LinearMap.codRestrict L κ hκv
  have hκ' : ∀ z, (κ' z : FreeCover R N₂) = κ z := fun z => rfl
  have hsmul_mem : ∀ (a : I) (x : FreeCover R N₂), (a : R) • x ∈ LinearMap.range κ := by
    intro a x
    refine ⟨Finsupp.mapRange (fun r => (⟨a * r, I.mul_mem_right r a.2⟩ : I))
      (Subtype.ext (mul_zero (a : R))) (e x), ?_⟩
    apply e.injective
    change e (e.symm (mr _)) = e ((a : R) • x)
    rw [LinearEquiv.apply_symm_apply, map_smul]
    ext n
    simp [mr]
  set K := LinearMap.range κ with hK
  have htorG : Module.IsTorsionBySet R (FreeCover R N₂ ⧸ K) I := by
    rintro x ⟨a, ha⟩
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact hsmul_mem ⟨a, ha⟩ x
  set QL : Submodule R (FreeCover R N₂ ⧸ K) := Submodule.map K.mkQ L with hQL
  have htorL : Module.IsTorsionBySet R QL I := by
    rintro x a
    apply Subtype.ext
    exact htorG (x := (x : FreeCover R N₂ ⧸ K)) (a := a)
  let qL : L →ₗ[R] QL :=
    LinearMap.codRestrict QL (K.mkQ ∘ₗ L.subtype) (fun l => Submodule.mem_map_of_mem l.2)
  have hqL : Function.Surjective qL := by
    rintro ⟨_, ⟨l, hl, rfl⟩⟩
    exact ⟨⟨l, hl⟩, rfl⟩
  have hexact : Function.Exact κ' qL := by
    intro l
    constructor
    · intro hl
      have hl' : K.mkQ (l : FreeCover R N₂) = 0 := congrArg Subtype.val hl
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hl'
      obtain ⟨z, hz⟩ := hl'
      exact ⟨z, Subtype.ext hz⟩
    · rintro ⟨z, rfl⟩
      apply Subtype.ext
      change K.mkQ (κ z) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨z, rfl⟩
  have hsq : QL.subtype ∘ₗ qL = K.mkQ ∘ₗ L.subtype := by ext; rfl
  rw [injective_iff_map_eq_zero]
  intro y hy
  have h1 : (QL.subtype.lTensor M) ((qL.lTensor M) y) = 0 := by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hsq,
      LinearMap.lTensor_comp, LinearMap.comp_apply, hy, map_zero]
  have h2 : (qL.lTensor M) y = 0 :=
    hsplit (Q₁ := QL) (Q₂ := FreeCover R N₂ ⧸ K) QL.subtype (Submodule.injective_subtype _)
      htorL htorG (by rw [h1, map_zero])
  have hex := lTensor_exact (N := L) (P := QL) M hexact hqL
  obtain ⟨w, hw⟩ := (hex _).mp h2
  have h3 : (κ.lTensor M) w = 0 := by
    have : κ = L.subtype ∘ₗ κ' := (LinearMap.subtype_comp_codRestrict _ _ _).symm
    rw [this, LinearMap.lTensor_comp, LinearMap.comp_apply, hw, hy]
  have h3' : (mr.lTensor M) w = 0 := by
    apply (e.symm.lTensor M).injective
    rw [map_zero]
    have : κ.lTensor M = (e.symm.lTensor M).toLinearMap ∘ₗ mr.lTensor M := by
      rw [LinearEquiv.coe_lTensor, ← LinearMap.lTensor_comp]
    have h := congrArg (fun φ => φ w) this
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
    rw [← h, h3]
  have h4 : w = 0 := lTensor_mapRange_injective I hI N₂ (by rw [h3', map_zero])
  rw [← hw, h4, map_zero]

theorem torVanish_of_extension {N' N N'' : Type u} [AddCommGroup N'] [AddCommGroup N]
    [AddCommGroup N''] [Module R N'] [Module R N] [Module R N'']
    (ι : N' →ₗ[R] N) (π : N →ₗ[R] N'') (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (hιπ : Function.Exact ι π)
    (h' : TorVanish R M N') (h'' : TorVanish R M N'') : TorVanish R M N := by
  classical
  intro N₁ N₂ _ _ _ _ f g hf hg hfg
  apply lTensor_injective_of_comap_cover f hf
  set v := cover (R := R) N₂
  set L := (LinearMap.range f).comap v
  let L' : Submodule R (FreeCover R N₂) := LinearMap.ker (π ∘ₗ g ∘ₗ v)
  have hLL' : L ≤ L' := by
    intro x hx
    have hx' : v x ∈ LinearMap.range f := hx
    rw [← hfg.linearMap_ker_eq, LinearMap.mem_ker] at hx'
    change π (g (v x)) = 0
    rw [hx', map_zero]
  have hsurj : Function.Surjective (π ∘ₗ g ∘ₗ v) :=
    hπ.comp (hg.comp (cover_surjective (R := R) N₂))
  have hL' : Function.Injective (L'.subtype.lTensor M) :=
    h'' (N₁ := L') (N₂ := FreeCover R N₂) L'.subtype (π ∘ₗ g ∘ₗ v)
      (Submodule.injective_subtype _) hsurj (LinearMap.exact_subtype_ker_map _)
  let e := LinearEquiv.ofInjective ι hι
  have he : ∀ y : LinearMap.range ι, ι (e.symm y) = y := fun y => by
    have := LinearEquiv.ofInjective_apply ι (h := hι) (e.symm y)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm
  have hmem : ∀ l : L', g (v l) ∈ LinearMap.range ι := by
    intro l
    rw [← hιπ.linearMap_ker_eq, LinearMap.mem_ker]
    exact l.2
  let ρ₀ : L' →ₗ[R] LinearMap.range ι :=
    LinearMap.codRestrict (LinearMap.range ι) ((g ∘ₗ v).domRestrict L') hmem
  let ρ : L' →ₗ[R] N' := e.symm.toLinearMap ∘ₗ ρ₀
  have hρ_apply : ∀ l : L', ι (ρ l) = g (v l) := fun l => by
    change ι (e.symm (ρ₀ l)) = g (v l)
    rw [he]
    rfl
  have hρ : Function.Surjective ρ := by
    intro n
    obtain ⟨x, hx⟩ := (hg.comp (cover_surjective (R := R) N₂)) (ι n)
    refine ⟨⟨x, ?_⟩, hι ?_⟩
    · change π (g (v x)) = 0
      change π ((g ∘ v) x) = 0
      rw [hx]
      exact hιπ.apply_apply_eq_zero n
    · rw [hρ_apply]
      exact hx
  have hexact : Function.Exact (Submodule.inclusion hLL') ρ := by
    rw [LinearMap.exact_iff]
    ext l
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hl
      have : g (v l) = 0 := by rw [← hρ_apply, hl, map_zero]
      have hl' : (l : FreeCover R N₂) ∈ L := by
        change v l ∈ LinearMap.range f
        rw [← hfg.linearMap_ker_eq, LinearMap.mem_ker]
        exact this
      exact ⟨⟨l, hl'⟩, rfl⟩
    · rintro ⟨l₀, rfl⟩
      apply hι
      rw [hρ_apply, map_zero]
      have : v (l₀ : FreeCover R N₂) ∈ LinearMap.range f := l₀.2
      rw [← hfg.linearMap_ker_eq, LinearMap.mem_ker] at this
      exact this
  have hL : Function.Injective ((Submodule.inclusion hLL').lTensor M) :=
    h' (N₁ := L) (N₂ := L') (Submodule.inclusion hLL') ρ (Submodule.inclusion_injective hLL')
      hρ hexact
  have : L.subtype = L'.subtype ∘ₗ Submodule.inclusion hLL' := by ext; rfl
  rw [this, LinearMap.lTensor_comp]
  exact hL'.comp hL

theorem torVanish_of_subsingleton {N : Type u} [AddCommGroup N] [Module R N]
    [Subsingleton N] : TorVanish R M N := by
  intro N₁ N₂ _ _ _ _ f g hf hg hfg
  have hsurj : Function.Surjective f := by
    intro y
    have : g y = 0 := Subsingleton.elim _ _
    exact (hfg y).mp this
  let e := LinearEquiv.ofBijective f ⟨hf, hsurj⟩
  have : f.lTensor M = (e.lTensor M).toLinearMap := by
    ext; rfl
  rw [this]
  exact (e.lTensor M).injective

theorem torVanish_of_torsion_pow (I : Ideal R)
    (hsplit : ∀ ⦃Q₁ Q₂ : Type u⦄ [AddCommGroup Q₁] [AddCommGroup Q₂] [Module R Q₁]
      [Module R Q₂] (g : Q₁ →ₗ[R] Q₂), Function.Injective g →
      Module.IsTorsionBySet R Q₁ I → Module.IsTorsionBySet R Q₂ I →
      Function.Injective (g.lTensor M))
    (hI : Function.Injective (I.subtype.lTensor M)) (n : ℕ) :
    ∀ {N : Type u} [AddCommGroup N] [Module R N],
      Module.IsTorsionBySet R N (I ^ n : Ideal R) → TorVanish R M N := by
  induction n with
  | zero =>
    intro N _ _ hN
    have : Subsingleton N := by
      refine ⟨fun x y => ?_⟩
      have hx : (1 : R) • x = 0 :=
        hN (a := ⟨1, by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩)
      have hy : (1 : R) • y = 0 :=
        hN (a := ⟨1, by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩)
      rw [one_smul] at hx hy
      rw [hx, hy]
    exact torVanish_of_subsingleton
  | succ n ih =>
    intro N _ _ hN
    let N' : Submodule R N := I • ⊤
    have hN' : Module.IsTorsionBySet R N' (I ^ n : Ideal R) := by
      rintro ⟨x, hx⟩ ⟨a, ha⟩
      apply Subtype.ext
      change a • x = 0
      induction hx using Submodule.smul_induction_on' with
      | smul b hb y hy =>
        rw [smul_smul]
        have : a * b ∈ I ^ (n + 1) := by
          rw [pow_succ]
          exact Ideal.mul_mem_mul ha hb
        exact hN (a := ⟨_, this⟩)
      | add x hx y hy ihx ihy => rw [smul_add, ihx, ihy, add_zero]
    have hN'' : Module.IsTorsionBySet R (N ⧸ N') I := by
      rintro x ⟨a, ha⟩
      induction x using Submodule.Quotient.induction_on with
      | H x =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_smul ha Submodule.mem_top
    exact torVanish_of_extension N'.subtype N'.mkQ (Submodule.injective_subtype _)
      (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ N') (ih hN')
      (torVanish_of_torsion I hsplit hI hN'')

end KernelTransfer

section Tail

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

theorem ker_le_range_of_torVanish (𝔞 J : Ideal R)
    (h : TorVanish R M (R ⧸ (𝔞 ⊔ J))) (x : M ⊗[R] 𝔞) (hx : (𝔞.subtype.lTensor M) x = 0) :
    x ∈ LinearMap.range ((Submodule.inclusion (inf_le_left : 𝔞 ⊓ J ≤ 𝔞)).lTensor M) := by
  have hinj : Function.Injective ((𝔞 ⊔ J).subtype.lTensor M) :=
    h (𝔞 ⊔ J).subtype (𝔞 ⊔ J).mkQ (Submodule.injective_subtype _) (Submodule.mkQ_surjective _)
      (LinearMap.exact_subtype_mkQ _)
  have hx1 : ((Submodule.inclusion (le_sup_left : 𝔞 ≤ 𝔞 ⊔ J)).lTensor M) x = 0 := by
    apply hinj
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have : (𝔞 ⊔ J).subtype ∘ₗ Submodule.inclusion (le_sup_left : 𝔞 ≤ 𝔞 ⊔ J) = 𝔞.subtype := by
      ext; rfl
    rw [this, hx]
  let σ : (𝔞 × J : Type u) →ₗ[R] (𝔞 ⊔ J : Ideal R) :=
    (Submodule.inclusion (le_sup_left : 𝔞 ≤ 𝔞 ⊔ J)).coprod
      (Submodule.inclusion (le_sup_right : J ≤ 𝔞 ⊔ J))
  let τ : (𝔞 ⊓ J : Ideal R) →ₗ[R] (𝔞 × J : Type u) :=
    (Submodule.inclusion (inf_le_left : 𝔞 ⊓ J ≤ 𝔞)).prod
      (-(Submodule.inclusion (inf_le_right : 𝔞 ⊓ J ≤ J)))
  have hσ : Function.Surjective σ := by
    rintro ⟨z, hz⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  have hτσ : Function.Exact τ σ := by
    intro y
    constructor
    · intro hy
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := y
      have hab : a + b = 0 := congrArg Subtype.val hy
      have hb' : b = -a := by linear_combination hab
      subst hb'
      have haJ : a ∈ J := by simpa using J.neg_mem hb
      refine ⟨⟨a, ha, haJ⟩, ?_⟩
      ext <;> rfl
    · rintro ⟨⟨c, hc⟩, rfl⟩
      apply Subtype.ext
      change c + -c = 0
      rw [add_neg_cancel]
  have hex := lTensor_exact M hτσ hσ
  set ξ := ((LinearMap.inl R 𝔞 J).lTensor M) x with hξ
  have hξ0 : (σ.lTensor M) ξ = 0 := by
    rw [hξ, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have : σ ∘ₗ LinearMap.inl R 𝔞 J = Submodule.inclusion (le_sup_left : 𝔞 ≤ 𝔞 ⊔ J) := by
      ext; simp [σ]
    rw [this, hx1]
  obtain ⟨ζ, hζ⟩ := (hex _).mp hξ0
  refine ⟨ζ, ?_⟩
  have h1 : ((LinearMap.fst R 𝔞 J).lTensor M) ξ = x := by
    rw [hξ, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.fst_comp_inl,
      LinearMap.lTensor_id, LinearMap.id_apply]
  have h2 : LinearMap.fst R 𝔞 J ∘ₗ τ = Submodule.inclusion (inf_le_left : 𝔞 ⊓ J ≤ 𝔞) := by
    ext; rfl
  rw [← h2, LinearMap.lTensor_comp, LinearMap.comp_apply, hζ, h1]

theorem range_lTensor_inclusion_le_smul (𝔞 J 𝔟 : Ideal R) (h𝔟 : 𝔟 ≤ J * 𝔞) (hle : 𝔟 ≤ 𝔞) :
    LinearMap.range ((Submodule.inclusion hle).lTensor M) ≤
      (J • ⊤ : Submodule R (M ⊗[R] 𝔞)) := by
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul m b =>
    rw [LinearMap.lTensor_tmul]
    obtain ⟨b, hb⟩ := b
    have hb' : b ∈ J * 𝔞 := h𝔟 hb
    have key : ∀ (c : R) (hc : c ∈ J * 𝔞) (hc' : c ∈ 𝔞),
        m ⊗ₜ[R] (⟨c, hc'⟩ : 𝔞) ∈ (J • ⊤ : Submodule R (M ⊗[R] 𝔞)) := by
      intro c hc
      rw [← Ideal.smul_eq_mul] at hc
      induction hc using Submodule.smul_induction_on' with
      | smul r hr n hn =>
        intro hc'
        have : (⟨r • n, hc'⟩ : 𝔞) = r • (⟨n, hn⟩ : 𝔞) := Subtype.ext rfl
        rw [this, TensorProduct.tmul_smul]
        exact Submodule.smul_mem_smul hr Submodule.mem_top
      | add c hc d hd ihc ihd =>
        intro hcd
        have hc𝔞 : c ∈ 𝔞 := Ideal.mul_le_right hc
        have hd𝔞 : d ∈ 𝔞 := Ideal.mul_le_right hd
        have : (⟨c + d, hcd⟩ : 𝔞) = ⟨c, hc𝔞⟩ + ⟨d, hd𝔞⟩ := Subtype.ext rfl
        rw [this, TensorProduct.tmul_add]
        exact Submodule.add_mem _ (ihc hc𝔞) (ihd hd𝔞)
    exact key b hb' (hle hb)
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

variable {S : Type*} [CommRing S] [Algebra R S] [Module S M] [IsScalarTower R S M]

theorem finite_lTensor_ideal [IsNoetherianRing R] [Module.Finite S M] (𝔞 : Ideal R) :
    Module.Finite S (M ⊗[R] 𝔞) := by
  classical
  have h𝔞 : (⊤ : Submodule R 𝔞).FG := Module.Finite.fg_top
  obtain ⟨t, ht⟩ := h𝔞
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := S) (M := M))
  refine ⟨⟨(s ×ˢ t).image (fun p => p.1 ⊗ₜ[R] p.2), ?_⟩⟩
  rw [eq_top_iff]
  rintro z -
  induction z using TensorProduct.inductionOn with
  | tmul m a =>
    have hm : m ∈ Submodule.span S (s : Set M) := by rw [hs]; exact Submodule.mem_top
    have ha : a ∈ Submodule.span R (t : Set 𝔞) := by rw [ht]; exact Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m hm =>
      induction ha using Submodule.span_induction with
      | mem a ha =>
        apply Submodule.subset_span
        simp only [Finset.coe_image, Finset.coe_product, Set.mem_image, Set.mem_prod,
          Prod.exists]
        exact ⟨m, a, ⟨hm, ha⟩, rfl⟩
      | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
      | add a b _ _ iha ihb => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ iha ihb
      | smul r a _ iha =>
        rw [TensorProduct.tmul_smul, ← algebraMap_smul S r]
        exact Submodule.smul_mem _ _ iha
    | zero => rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _
    | add m m' _ _ ihm ihm' => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ ihm ihm'
    | smul r m _ ihm =>
      rw [← TensorProduct.smul_tmul']
      exact Submodule.smul_mem _ _ ihm
  | add x y hx hy => exact Submodule.add_mem _ hx hy

theorem flat_of_torVanish_pow [IsNoetherianRing R] [IsNoetherianRing S] [Module.Finite S M]
    (I : Ideal R) (hIS : I.map (algebraMap R S) ≤ (⊥ : Ideal S).jacobson)
    (hTV : ∀ (n : ℕ) (N : Type u) [AddCommGroup N] [Module R N],
      Module.IsTorsionBySet R N (I ^ n : Ideal R) → TorVanish R M N) :
    Module.Flat R M := by
  rw [Module.Flat.iff_lTensor_injective']
  intro 𝔞
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul I (𝔞 : Submodule R R)
  have hAR : ∀ m : ℕ, 𝔞 ⊓ I ^ (m + c) ≤ I ^ m * 𝔞 := by
    intro m
    have h := hc (m + c) (by omega)
    rw [Nat.add_sub_cancel] at h
    intro y hy
    have hy' : y ∈ I ^ (m + c) • (⊤ : Submodule R R) ⊓ 𝔞 := by
      refine ⟨?_, hy.1⟩
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
      exact hy.2
    rw [h] at hy'
    have : I ^ m • (I ^ c • (⊤ : Submodule R R) ⊓ 𝔞) ≤ I ^ m * 𝔞 := by
      rw [← Ideal.smul_eq_mul]
      exact Submodule.smul_mono le_rfl inf_le_right
    exact this hy'
  have hmem : ∀ m : ℕ, x ∈ (I ^ m • ⊤ : Submodule R (M ⊗[R] 𝔞)) := by
    intro m
    have htor : Module.IsTorsionBySet R (R ⧸ (𝔞 ⊔ I ^ (m + c))) (I ^ (m + c) : Ideal R) := by
      rintro y ⟨a, ha⟩
      induction y using Submodule.Quotient.induction_on with
      | H y =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
        exact Submodule.mem_sup_right (Ideal.mul_mem_right _ _ ha)
    have h1 := ker_le_range_of_torVanish 𝔞 (I ^ (m + c)) (hTV (m + c) _ htor) x hx
    have hle : 𝔞 ⊓ I ^ (m + c) ≤ I ^ m * 𝔞 := hAR m
    have hle' : I ^ m * 𝔞 ≤ 𝔞 := Ideal.mul_le_right
    have hfac : Submodule.inclusion (inf_le_left : 𝔞 ⊓ I ^ (m + c) ≤ 𝔞) =
        Submodule.inclusion hle' ∘ₗ Submodule.inclusion hle := by ext; rfl
    rw [hfac, LinearMap.lTensor_comp] at h1
    have h2 : x ∈ LinearMap.range ((Submodule.inclusion hle').lTensor M) :=
      LinearMap.range_comp_le_range _ _ h1
    exact range_lTensor_inclusion_le_smul 𝔞 (I ^ m) (I ^ m * 𝔞) le_rfl hle' h2
  have : Module.Finite S (M ⊗[R] 𝔞) := finite_lTensor_ideal 𝔞
  have hmemS : ∀ m : ℕ, x ∈ ((I.map (algebraMap R S)) ^ m • ⊤ : Submodule S (M ⊗[R] 𝔞)) := by
    intro m
    have key : ∀ y ∈ (I ^ m • ⊤ : Submodule R (M ⊗[R] 𝔞)),
        y ∈ ((I.map (algebraMap R S)) ^ m • ⊤ : Submodule S (M ⊗[R] 𝔞)) := by
      intro y hy
      induction hy using Submodule.smul_induction_on' with
      | smul r hr z _ =>
        rw [← algebraMap_smul S r z]
        apply Submodule.smul_mem_smul _ Submodule.mem_top
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hr
      | add y _ z _ ihy ihz => exact Submodule.add_mem _ ihy ihz
    exact key x (hmem m)
  have hKrull := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := M ⊗[R] 𝔞)
    (I.map (algebraMap R S)) (by simpa only [Ideal.jacobson_bot] using hIS)
  have : x ∈ (⨅ i : ℕ, (I.map (algebraMap R S)) ^ i • ⊤ : Submodule S (M ⊗[R] 𝔞)) :=
    (Submodule.mem_iInf _).mpr hmemS
  rw [hKrull] at this
  exact (Submodule.mem_bot S).mp this

end Tail

section Split

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
variable {S : Type*} [CommRing S] [Algebra R S] [Module S M] [IsScalarTower R S M]

theorem isLocalizedModule_id_of_units (T : Submonoid R)
    (hT : ∀ t : T, IsUnit (algebraMap R S t)) :
    IsLocalizedModule T (LinearMap.id : M →ₗ[R] M) where
  map_units t := by
    obtain ⟨w, hw⟩ := hT t
    rw [Module.End.isUnit_iff]
    have hsmul : ∀ m : M, (t : R) • m = (w : S) • m := fun m => by
      rw [hw, algebraMap_smul]
    constructor
    · intro a b hab
      have hab' : (t : R) • a = (t : R) • b := hab
      rw [hsmul, hsmul] at hab'
      have := congrArg (fun m => (↑w⁻¹ : S) • m) hab'
      simp only [smul_smul, Units.inv_mul, one_smul] at this
      exact this
    · intro b
      refine ⟨(↑w⁻¹ : S) • b, ?_⟩
      change (t : R) • ((↑w⁻¹ : S) • b) = b
      rw [hsmul, smul_smul, Units.mul_inv, one_smul]
  surj y := ⟨(y, 1), by
    change (1 : R) • y = y
    exact one_smul R y⟩
  exists_of_eq h := ⟨1, by simpa using h⟩

theorem isTorsionBySet_baseChange (p : Ideal R) [p.IsPrime] {Q : Type*} [AddCommGroup Q]
    [Module R Q] (hQ : Module.IsTorsionBySet R Q p) :
    Module.IsTorsionBySet (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] Q)
      (IsLocalRing.maximalIdeal (Localization.AtPrime p)) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map,
    ← Module.isTorsionBySet_iff_is_torsion_by_span]
  rintro x ⟨_, ⟨a, ha, rfl⟩⟩
  induction x using TensorProduct.inductionOn with
  | tmul b q =>
    change (algebraMap R _ a) • (b ⊗ₜ[R] q) = 0
    have : a • q = 0 := hQ (a := ⟨a, ha⟩)
    rw [TensorProduct.smul_tmul', algebraMap_smul, TensorProduct.smul_tmul, this,
      TensorProduct.tmul_zero]
  | add x y hx hy =>
    change _ • (x + y) = (0 : Localization.AtPrime p ⊗[R] Q)
    rw [smul_add]
    change _ • x = (0 : Localization.AtPrime p ⊗[R] Q) at hx
    change _ • y = (0 : Localization.AtPrime p ⊗[R] Q) at hy
    rw [hx, hy, add_zero]

theorem lTensor_injective_of_torsion (p : Ideal R) [p.IsPrime]
    (hunit : ∀ t : p.primeCompl, IsUnit (algebraMap R S t))
    {Q₁ Q₂ : Type*} [AddCommGroup Q₁] [AddCommGroup Q₂] [Module R Q₁] [Module R Q₂]
    (g : Q₁ →ₗ[R] Q₂) (hg : Function.Injective g)
    (h₂ : Module.IsTorsionBySet R Q₂ p) :
    Function.Injective (g.lTensor M) := by
  let Rp := Localization.AtPrime p
  have : IsLocalizedModule p.primeCompl (LinearMap.id : M →ₗ[R] M) :=
    isLocalizedModule_id_of_units (S := S) p.primeCompl hunit
  let : Module Rp M := IsLocalizedModule.module p.primeCompl (LinearMap.id : M →ₗ[R] M)
  have : IsScalarTower R Rp M :=
    IsLocalizedModule.isScalarTower_module p.primeCompl (LinearMap.id : M →ₗ[R] M)
  let gp : Rp ⊗[R] Q₁ →ₗ[Rp] Rp ⊗[R] Q₂ := g.baseChange Rp
  have hflat : Module.Flat R Rp := IsLocalization.flat Rp p.primeCompl
  have hgp : Function.Injective gp := Module.Flat.lTensor_preserves_injective_linearMap g hg
  have htor := isTorsionBySet_baseChange p h₂
  have : IsSemisimpleModule Rp (Rp ⊗[R] Q₂) := by
    let : Module (IsLocalRing.ResidueField Rp) (Rp ⊗[R] Q₂) := htor.module
    have : IsSemisimpleModule (IsLocalRing.ResidueField Rp) (Rp ⊗[R] Q₂) := inferInstance
    exact (Module.IsTorsionBySet.isSemisimpleModule_iff htor).mp this
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property gp hgp LinearMap.id
  have hinj : Function.Injective (gp.lTensor M) := by
    intro x y hxy
    have := congrArg (r.lTensor M) hxy
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hr,
      LinearMap.lTensor_id, LinearMap.id_apply, LinearMap.id_apply] at this
  let c₁ := TensorProduct.AlgebraTensorModule.cancelBaseChange R Rp Rp M Q₁
  let c₂ := TensorProduct.AlgebraTensorModule.cancelBaseChange R Rp Rp M Q₂
  have hnat : ∀ x, c₂ (gp.lTensor M x) = g.lTensor M (c₁ x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul m y =>
      induction y using TensorProduct.inductionOn with
      | tmul a q =>
        simp [c₁, c₂, gp, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
      | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
    | add x y hx hy => simp only [map_add, hx, hy]
  intro x y hxy
  obtain ⟨x, rfl⟩ := c₁.surjective x
  obtain ⟨y, rfl⟩ := c₁.surjective y
  rw [← hnat, ← hnat] at hxy
  rw [hinj (c₂.injective hxy)]

end Split

theorem flat_of_comap_maximalIdeal_lTensor_injective
    {R : Type u} {S : Type*} {M : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [IsNoetherianRing S] [IsLocalRing S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [Module.Finite S M]
    (h : Function.Injective
      (((IsLocalRing.maximalIdeal S).comap (algebraMap R S)).subtype.lTensor M)) :
    Module.Flat R M := by
  set p := (IsLocalRing.maximalIdeal S).comap (algebraMap R S) with hp
  have hunit : ∀ t : p.primeCompl, IsUnit (algebraMap R S t) := by
    intro t
    have ht : algebraMap R S t ∉ IsLocalRing.maximalIdeal S := fun h' => t.2
      (Ideal.mem_comap.mpr h')
    exact IsLocalRing.notMem_maximalIdeal.mp ht
  have hsplit : ∀ ⦃Q₁ Q₂ : Type u⦄ [AddCommGroup Q₁] [AddCommGroup Q₂] [Module R Q₁]
      [Module R Q₂] (g : Q₁ →ₗ[R] Q₂), Function.Injective g →
      Module.IsTorsionBySet R Q₁ p → Module.IsTorsionBySet R Q₂ p →
      Function.Injective (g.lTensor M) :=
    fun Q₁ Q₂ _ _ _ _ g hg _ h₂ => lTensor_injective_of_torsion (S := S) p hunit g hg h₂
  refine flat_of_torVanish_pow (S := S) p ?_
    (fun n N _ _ hN => torVanish_of_torsion_pow p hsplit h n hN)
  calc p.map (algebraMap R S) ≤ IsLocalRing.maximalIdeal S := Ideal.map_le_iff_le_comap.mpr le_rfl
    _ ≤ (⊥ : Ideal S).jacobson := IsLocalRing.maximalIdeal_le_jacobson _

end LocalFlatnessCriterionAtPrime

end

end Module_flat_of_comap_maximalIdeal_rTensor_injective
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Module_flat_of_comap_maximalIdeal_rTensor_injective
open TensorProduct LinearMap
theorem Module.flat_of_comap_maximalIdeal_rTensor_injective
    {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [IsNoetherianRing S] [IsLocalRing S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [Module.Finite S M]
    (p : Ideal R) (hp : (IsLocalRing.maximalIdeal S).comap (algebraMap R S) = p)
    (h : Function.Injective (p.subtype.rTensor M)) :
    Module.Flat R M := by
  subst hp
  exact LocalFlatnessCriterionAtPrime.flat_of_comap_maximalIdeal_lTensor_injective
    (S := S) ((LinearMap.lTensor_inj_iff_rTensor_inj M _).mpr h)
end
end ProofImplementation

end Src_DotTwoNeronPort131

section Src_DotTwoNeronPort159

universe v u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal

local instance PresheafOfModules.PullbackMonoidal.commRingAt {E : Type u₁} [Category.{v₁} E]
    (T : Eᵒᵖ ⥤ CommRingCat.{u}) (X : Eᵒᵖ) :
    CommRing ((T ⋙ forget₂ CommRingCat RingCat).obj X) :=
  inferInstanceAs (CommRing (T.obj X))

local instance PresheafOfModules.PullbackMonoidal.moduleAt {E : Type u₁} [Category.{v₁} E]
    (T : Eᵒᵖ ⥤ CommRingCat.{u})
    (M : PresheafOfModules.{u} (T ⋙ forget₂ CommRingCat RingCat)) (X : Eᵒᵖ) :
    Module (T.obj X) (M.obj X) := (M.obj X).isModule

namespace PresheafOfModules

section restrictScalars

variable {C : Type u₁} [Category.{v₁} C] {R S : Cᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ R)

abbrev ringCatHom : S ⋙ forget₂ CommRingCat RingCat ⟶ R ⋙ forget₂ CommRingCat RingCat :=
  Functor.whiskerRight φ (forget₂ CommRingCat RingCat)

noncomputable abbrev restrictScalarsAt (U : Cᵒᵖ) : ModuleCat.{u} (R.obj U) ⥤ ModuleCat.{u} (S.obj U)
  :=
  ModuleCat.restrictScalars (φ.app U).hom

noncomputable def restrictScalarsε :
    𝟙_ (PresheafOfModules.{u} (S ⋙ forget₂ _ _)) ⟶
      (restrictScalars (ringCatHom φ)).obj (𝟙_ (PresheafOfModules.{u} (R ⋙ forget₂ _ _))) where
  app U := ε (restrictScalarsAt φ U)
  naturality {U V} i := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (s : S.obj U) => ?_)
    change ε (restrictScalarsAt φ V) (S.map i s) = R.map i (ε (restrictScalarsAt φ U) s)
    erw [ModuleCat.restrictScalars_η, ModuleCat.restrictScalars_η]
    exact ConcreteCategory.congr_hom (φ.naturality i) s

noncomputable def restrictScalarsμ (M N : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) :
    (restrictScalars (ringCatHom φ)).obj M ⊗ (restrictScalars (ringCatHom φ)).obj N ⟶
      (restrictScalars (ringCatHom φ)).obj (M ⊗ N) where
  app U := μ (restrictScalarsAt φ U) (M.obj U) (N.obj U)
  naturality {U V} i := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro m n
    have hS := PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul
      (M₁ := (restrictScalars (ringCatHom φ)).obj M)
      (M₂ := (restrictScalars (ringCatHom φ)).obj N) i m n
    have hR := PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul
      (M₁ := M) (M₂ := N) i m n
    have hU := ModuleCat.restrictScalars_μ_tmul (φ.app U).hom (M.obj U) (N.obj U) m n
    have hV := ModuleCat.restrictScalars_μ_tmul (φ.app V).hom (M.obj V) (N.obj V)
      (M.map i m) (N.map i n)
    exact ((congrArg (μ (restrictScalarsAt φ V) (M.obj V) (N.obj V)) hS).trans hV).trans
      ((congrArg ((M ⊗ N).map i) hU).trans hR).symm

noncomputable instance restrictScalars_laxMonoidal :
    (restrictScalars (ringCatHom φ)).LaxMonoidal where
  ε := restrictScalarsε φ
  μ M N := restrictScalarsμ φ M N
  μ_natural_left f N := by
    ext1 U
    simp only [comp_app, PresheafOfModulesOfCommRing.whiskerRight_app, restrictScalars_map_app]
    exact μ_natural_left (restrictScalarsAt φ U) (f.app U) (N.obj U)
  μ_natural_right M f := by
    ext1 U
    simp only [comp_app, PresheafOfModulesOfCommRing.whiskerLeft_app, restrictScalars_map_app]
    exact μ_natural_right (restrictScalarsAt φ U) (M.obj U) (f.app U)
  associativity M N P := by
    ext1 U
    simp only [comp_app, PresheafOfModulesOfCommRing.whiskerRight_app,
      PresheafOfModulesOfCommRing.whiskerLeft_app, restrictScalars_map_app,
      PresheafOfModulesOfCommRing.associator_hom_app]
    exact associativity (restrictScalarsAt φ U) (M.obj U) (N.obj U) (P.obj U)
  left_unitality M := by
    ext1 U
    simp only [comp_app, PresheafOfModulesOfCommRing.whiskerRight_app, restrictScalars_map_app,
      PresheafOfModulesOfCommRing.leftUnitor_hom_app]
    exact left_unitality (restrictScalarsAt φ U) (M.obj U)
  right_unitality M := by
    ext1 U
    simp only [comp_app, PresheafOfModulesOfCommRing.whiskerLeft_app, restrictScalars_map_app,
      PresheafOfModulesOfCommRing.rightUnitor_hom_app]
    exact right_unitality (restrictScalarsAt φ U) (M.obj U)

end restrictScalars

section pushforward

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)
  {R : Dᵒᵖ ⥤ CommRingCat.{u}} {S : Cᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ F.op ⋙ R)

noncomputable instance pushforward_laxMonoidal :
    (pushforward (R := R ⋙ forget₂ _ _) (ringCatHom φ)).LaxMonoidal :=
  inferInstanceAs (pushforward₀OfCommRingCat F R ⋙
    restrictScalars (ringCatHom (R := F.op ⋙ R) φ)).LaxMonoidal

noncomputable instance pullback_oplaxMonoidal
    [(pushforward (R := R ⋙ forget₂ _ _) (ringCatHom φ)).IsRightAdjoint] :
    (pullback (R := R ⋙ forget₂ _ _) (ringCatHom φ)).OplaxMonoidal :=
  (pullbackPushforwardAdjunction (R := R ⋙ forget₂ _ _) (ringCatHom φ)).leftAdjointOplaxMonoidal

end pushforward

end PresheafOfModules

namespace CategoryTheory
namespace Limits

lemma isIso_app_of_isColimit {𝒜 : Type*} [Category 𝒜] {ℬ : Type*} [Category ℬ]
    {J : Type*} [Category J] {H₁ H₂ : 𝒜 ⥤ ℬ} (τ : H₁ ⟶ H₂) {K : J ⥤ 𝒜} {c : Cocone K}
    (hc : IsColimit c) [PreservesColimit K H₁] [PreservesColimit K H₂]
    (h : ∀ j, IsIso (τ.app (K.obj j))) : IsIso (τ.app c.pt) := by
  let hc₁ := isColimitOfPreserves H₁ hc
  let hc₂ := isColimitOfPreserves H₂ hc
  let s : Cocone (K ⋙ H₂) :=
    { pt := H₁.obj c.pt
      ι := { app := fun j => inv (τ.app (K.obj j)) ≫ H₁.map (c.ι.app j)
             naturality := fun j j' g => by
               dsimp
               rw [← cancel_epi (τ.app (K.obj j))]
               simp only [Category.comp_id, IsIso.hom_inv_id_assoc]
               rw [← τ.naturality_assoc, IsIso.hom_inv_id_assoc, ← H₁.map_comp, Cocone.w] } }
  refine ⟨hc₂.desc s, ?_, ?_⟩
  · apply hc₁.hom_ext
    intro j
    have := hc₂.fac s j
    dsimp [s] at this ⊢
    rw [Category.comp_id, τ.naturality_assoc, this, IsIso.hom_inv_id_assoc]
  · apply hc₂.hom_ext
    intro j
    have := hc₂.fac s j
    dsimp [s] at this ⊢
    have hra1 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ this; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra1); rw [Category.comp_id, hra1, τ.naturality, IsIso.inv_hom_id_assoc]

end Limits
end CategoryTheory

namespace PresheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}


lemma freeObj_map_freeMk (T : Cᵒᵖ ⥤ Type u) {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : T.obj X) :
    (freeObj (R := (R ⋙ forget₂ CommRingCat RingCat)) T).map f (ModuleCat.freeMk x) = ModuleCat.freeMk (T.map f x) := by
  exact ModuleCat.freeDesc_apply
    (R := R.obj X)
    (M := (ModuleCat.restrictScalars ((R ⋙ forget₂ CommRingCat RingCat).map f).hom).obj ((freeObj (R
      := (R ⋙ forget₂ CommRingCat RingCat)) T).obj Y))
    (↾fun z => ModuleCat.freeMk (T.map f z)) x

noncomputable def freeεIso :
    𝟙_ (PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) ≅ (free (R ⋙ forget₂ CommRingCat RingCat)).obj (𝟙_ (Cᵒᵖ ⥤ Type u)) :=
  isoMk (fun X => ModuleCat.FreeMonoidal.εIso (R.obj X)) (by
    intro X Y f
    refine ModuleCat.hom_ext (LinearMap.ext fun (r : R.obj X) => ?_)
    have h1 : ∀ (Z : Cᵒᵖ) (s : R.obj Z), (ModuleCat.FreeMonoidal.εIso (R.obj Z)).hom s =
        s • ModuleCat.freeMk PUnit.unit := fun Z s => by
      have := (ModuleCat.FreeMonoidal.εIso (R.obj Z)).hom.hom.map_smul s (1 : R.obj Z)
      rw [smul_eq_mul, mul_one] at this
      exact this
    change (ModuleCat.FreeMonoidal.εIso (R.obj Y)).hom ((unit (R ⋙ forget₂ CommRingCat RingCat)).map f r) =
      ((free (R ⋙ forget₂ CommRingCat RingCat)).obj (𝟙_ (Cᵒᵖ ⥤ Type u))).map f
        ((ModuleCat.FreeMonoidal.εIso (R.obj X)).hom r)
    let P : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat) := (free (R ⋙ forget₂ CommRingCat RingCat)).obj (𝟙_ (Cᵒᵖ ⥤ Type u))
    have hm := P.map_smul f r (ModuleCat.freeMk PUnit.unit)
    have hz : P.map f (ModuleCat.freeMk PUnit.unit) = ModuleCat.freeMk PUnit.unit :=
      freeObj_map_freeMk (R := R) (𝟙_ (Cᵒᵖ ⥤ Type u)) f PUnit.unit
    exact (h1 Y (R.map f r)).trans
      ((congrArg (fun z : P.obj Y => R.map f r • z) hz).symm.trans
        (hm.symm.trans (congrArg (P.map f) (h1 X r).symm))))

noncomputable def freeμIso (F G : Cᵒᵖ ⥤ Type u) :
    (free (R ⋙ forget₂ CommRingCat RingCat)).obj F ⊗ (free (R ⋙ forget₂ CommRingCat RingCat)).obj G ≅ (free (R ⋙ forget₂ CommRingCat RingCat)).obj (F ⊗ G) :=
  isoMk (fun X => ModuleCat.FreeMonoidal.μIso (R.obj X) (F.obj X) (G.obj X)) (by
    intro X Y f
    apply (cancel_epi (C := ModuleCat (R.obj X))
      (ModuleCat.FreeMonoidal.μIso (R.obj X) (F.obj X) (G.obj X)).inv).mp
    erw [Iso.inv_hom_id_assoc]
    apply ModuleCat.free_hom_ext
    rintro ⟨x, y⟩
    change (ModuleCat.FreeMonoidal.μIso (R.obj Y) (F.obj Y) (G.obj Y)).hom
      (((free (R ⋙ forget₂ CommRingCat RingCat)).obj F ⊗ (free (R ⋙ forget₂ CommRingCat RingCat)).obj G).map f
        ((ModuleCat.FreeMonoidal.μIso (R.obj X) (F.obj X) (G.obj X)).inv (ModuleCat.freeMk (x, y))))
          =
      ((free (R ⋙ forget₂ CommRingCat RingCat)).obj (F ⊗ G)).map f (ModuleCat.freeMk (x, y))
    erw [ModuleCat.FreeMonoidal.μIso_inv_freeMk]
    erw [PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul]
    erw [freeObj_map_freeMk, freeObj_map_freeMk, freeObj_map_freeMk]
    erw [ModuleCat.FreeMonoidal.μIso_hom_freeMk_tmul_freeMk]
    rfl)

@[simp] lemma freeμIso_hom_app (F G : Cᵒᵖ ⥤ Type u) (X : Cᵒᵖ) :
    (freeμIso (R := R) F G).hom.app X =
      (ModuleCat.FreeMonoidal.μIso (R.obj X) (F.obj X) (G.obj X)).hom := rfl
@[simp] lemma freeεIso_hom_app (X : Cᵒᵖ) :
    (freeεIso (R := R)).hom.app X = (ModuleCat.FreeMonoidal.εIso (R.obj X)).hom := rfl

noncomputable instance free_monoidal : (free (R ⋙ forget₂ CommRingCat RingCat)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := freeεIso
      μIso := freeμIso
      μIso_hom_natural_left := fun {F F'} f G => by
        ext1 X
        simp only [comp_app, PresheafOfModulesOfCommRing.whiskerRight_app, free_map_app,
          freeμIso_hom_app,
          Monoidal.whiskerRight_app]
        exact μ_natural_left (ModuleCat.free (R.obj X)) (f.app X) (G.obj X)
      μIso_hom_natural_right := fun {F F'} G f => by
        ext1 X
        simp only [comp_app, PresheafOfModulesOfCommRing.whiskerLeft_app, free_map_app,
          freeμIso_hom_app,
          Monoidal.whiskerLeft_app]
        exact μ_natural_right (ModuleCat.free (R.obj X)) (G.obj X) (f.app X)
      associativity := fun F G H => by
        ext1 X
        simp only [comp_app, PresheafOfModulesOfCommRing.whiskerRight_app,
          PresheafOfModulesOfCommRing.whiskerLeft_app, free_map_app, freeμIso_hom_app,
          PresheafOfModulesOfCommRing.associator_hom_app, Monoidal.associator_hom_app]
        exact associativity (ModuleCat.free (R.obj X)) (F.obj X) (G.obj X) (H.obj X)
      left_unitality := fun F => by
        ext1 X
        simp only [comp_app, PresheafOfModulesOfCommRing.whiskerRight_app, free_map_app,
          freeμIso_hom_app,
          PresheafOfModulesOfCommRing.leftUnitor_hom_app, Monoidal.leftUnitor_hom_app]
        exact left_unitality (ModuleCat.free (R.obj X)) (F.obj X)
      right_unitality := fun F => by
        ext1 X
        simp only [comp_app, PresheafOfModulesOfCommRing.whiskerLeft_app, free_map_app,
          freeμIso_hom_app,
          PresheafOfModulesOfCommRing.rightUnitor_hom_app, Monoidal.rightUnitor_hom_app]
        exact right_unitality (ModuleCat.free (R.obj X)) (F.obj X) }

end PresheafOfModules

namespace PresheafOfModules

namespace PullbackMonoidal

open Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  [HasFiniteProducts C] [HasFiniteProducts D]
  (F : C ⥤ D) [PreservesFiniteProducts F]
  {R : Dᵒᵖ ⥤ CommRingCat.{u}} {S : Cᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ F.op ⋙ R)


noncomputable abbrev pf : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat) ⥤ PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat RingCat) :=
  pushforward (R := (R ⋙ forget₂ CommRingCat RingCat)) (ringCatHom φ)

noncomputable abbrev pb : PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat RingCat) ⥤ PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat) :=
  pullback (R := (R ⋙ forget₂ CommRingCat RingCat)) (ringCatHom φ)

noncomputable abbrev adj : pb F φ ⊣ pf F φ := pullbackPushforwardAdjunction (R := (R ⋙ forget₂ CommRingCat RingCat)) (ringCatHom φ)

noncomputable abbrev gS (U : C) : PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat RingCat) := (free (S ⋙ forget₂ CommRingCat RingCat)).obj (yoneda.obj U)

noncomputable abbrev gR (V : D) : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat) := (free (R ⋙ forget₂ CommRingCat RingCat)).obj (yoneda.obj V)

noncomputable abbrev h₂ (U : C) :
    (pf F φ ⋙ coyoneda.obj (op (gS U))).CorepresentableBy (gR (F.obj U)) :=
  pushforwardCompCoyonedaFreeYonedaCorepresentableBy (R := (R ⋙ forget₂ CommRingCat RingCat)) (ringCatHom φ) U

noncomputable def u₂ (U : C) : gS U ⟶ (pf F φ).obj (gR (F.obj U)) :=
  (h₂ F φ U).homEquiv (𝟙 _)

omit [HasFiniteProducts C] [HasFiniteProducts D] [PreservesFiniteProducts F] in
lemma freeYonedaEquiv_apply' {M : PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat RingCat)} {X : C}
    (f : gS X ⟶ M) : freeYonedaEquiv f = f.app (op X) (ModuleCat.freeMk (𝟙 X)) := rfl

omit [HasFiniteProducts C] [HasFiniteProducts D] [PreservesFiniteProducts F] in
lemma gS_map_freeMk {U W W' : C} (a : W ⟶ U) (b : W' ⟶ W) :
    (gS (S := S) U).map b.op (ModuleCat.freeMk a) = ModuleCat.freeMk (b ≫ a) := by
  exact freeObj_map_freeMk (R := S) (yoneda.obj U) b.op a

omit [HasFiniteProducts C] [HasFiniteProducts D] [PreservesFiniteProducts F] in
lemma gR_map_freeMk {U W W' : D} (a : W ⟶ U) (b : W' ⟶ W) :
    (gR (R := R) U).map b.op (ModuleCat.freeMk a) = ModuleCat.freeMk (b ≫ a) := by
  exact freeObj_map_freeMk (R := R) (yoneda.obj U) b.op a

omit [HasFiniteProducts C] [HasFiniteProducts D] [PreservesFiniteProducts F] in
lemma free_map_app_freeMk {E : Type u} [SmallCategory E] {T : Eᵒᵖ ⥤ CommRingCat.{u}}
    {P Q : Eᵒᵖ ⥤ Type u} (ψ : P ⟶ Q) (X : Eᵒᵖ) (x : P.obj X) :
    ((free (T ⋙ forget₂ CommRingCat RingCat)).map ψ).app X (ModuleCat.freeMk x) =
      (ModuleCat.freeMk (ψ.app X x) : ((free (T ⋙ forget₂ CommRingCat RingCat)).obj Q).obj X) := by
  exact ModuleCat.free_map_apply (R := T.obj X) (ψ.app X) x

omit [HasFiniteProducts C] [HasFiniteProducts D] [PreservesFiniteProducts F] in
lemma freeμIso_inv_app_freeMk {E : Type u} [SmallCategory E] {T : Eᵒᵖ ⥤ CommRingCat.{u}}
    (P Q : Eᵒᵖ ⥤ Type u) (X : Eᵒᵖ) (z : (P ⊗ Q).obj X) :
    (freeμIso (R := T) P Q).inv.app X (ModuleCat.freeMk z) =
      (ModuleCat.freeMk z.1 ⊗ₜ[T.obj X] ModuleCat.freeMk z.2 :
        (((free (T ⋙ forget₂ CommRingCat RingCat)).obj P).obj X ⊗
          ((free (T ⋙ forget₂ CommRingCat RingCat)).obj Q).obj X :)) :=
  ModuleCat.FreeMonoidal.μIso_inv_freeMk _ z

omit [HasFiniteProducts C] [HasFiniteProducts D] [PreservesFiniteProducts F] in
lemma tensorHom_app_tmul {E : Type u} [SmallCategory E] {T : Eᵒᵖ ⥤ CommRingCat.{u}}
    {M₁ M₂ M₃ M₄ : PresheafOfModules.{u} (T ⋙ forget₂ CommRingCat RingCat)}
    (f : M₁ ⟶ M₂) (g : M₃ ⟶ M₄) (X : Eᵒᵖ) (m : M₁.obj X) (n : M₃.obj X) :
    DFunLike.coe (α := (M₁.obj X ⊗ M₃.obj X :)) (β := fun _ => (M₂.obj X ⊗ M₄.obj X :))
      ((f ⊗ₘ g).app X).hom (m ⊗ₜ[T.obj X] n) = f.app X m ⊗ₜ[T.obj X] g.app X n := by
  exact ModuleCat.MonoidalCategory.tensorHom_tmul _ _ _ _

omit [HasFiniteProducts C] [HasFiniteProducts D] [PreservesFiniteProducts F] in
lemma u₂_app_freeMk (U : C) {W : C} (a : W ⟶ U) :
    (u₂ F φ U).app (op W) (ModuleCat.freeMk a) =
      (ModuleCat.freeMk (F.map a) : (gR (R := R) (F.obj U)).obj (op (F.obj W))) := by
  have h1 : (u₂ F φ U).app (op U) (ModuleCat.freeMk (𝟙 U)) =
      (ModuleCat.freeMk (𝟙 (F.obj U)) : (gR (R := R) (F.obj U)).obj (op (F.obj U))) := by
    erw [freeYonedaEquiv_symm_app]; rfl
  have h2 := naturality_apply (u₂ F φ U) a.op (ModuleCat.freeMk (𝟙 U))
  rw [gS_map_freeMk, Category.comp_id] at h2
  rw [h2, h1]
  erw [pushforward_obj_map_apply]
  change (gR (R := R) (F.obj U)).map (F.map a).op (ModuleCat.freeMk (𝟙 (F.obj U))) = _
  rw [gR_map_freeMk, Category.comp_id]

noncomputable def e (U : C) : (pb F φ).obj (gS U) ≅ gR (F.obj U) where
  hom := ((adj F φ).homEquiv _ _).symm (u₂ F φ U)
  inv := (h₂ F φ U).homEquiv.symm ((adj F φ).unit.app (gS U))
  hom_inv_id := ((adj F φ).homEquiv _ _).injective (by
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    have := (h₂ F φ U).homEquiv_comp ((h₂ F φ U).homEquiv.symm ((adj F φ).unit.app (gS U))) (𝟙 _)
    rw [Category.id_comp, Equiv.apply_symm_apply] at this
    erw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id, Category.comp_id]
    exact this.symm)
  inv_hom_id := (h₂ F φ U).homEquiv.injective (by
    rw [(h₂ F φ U).homEquiv_comp, Equiv.apply_symm_apply]
    change (adj F φ).unit.app (gS U) ≫ (pf F φ).map (((adj F φ).homEquiv _ _).symm (u₂ F φ U)) =
      (h₂ F φ U).homEquiv (𝟙 _)
    erw [← (adj F φ).homEquiv_unit, Equiv.apply_symm_apply]
    rfl)

omit [HasFiniteProducts C] [HasFiniteProducts D] [PreservesFiniteProducts F] in
lemma unit_comp_map_e_hom (U : C) :
    (adj F φ).unit.app (gS U) ≫ (pf F φ).map (e F φ U).hom = u₂ F φ U := by
  change (adj F φ).unit.app (gS U) ≫ (pf F φ).map (((adj F φ).homEquiv _ _).symm (u₂ F φ U)) = _
  erw [← (adj F φ).homEquiv_unit, Equiv.apply_symm_apply]

noncomputable def yonedaTensorIso {E : Type u} [SmallCategory E] [HasFiniteProducts E] (U V : E) :
    yoneda.obj U ⊗ yoneda.obj V ≅ yoneda.obj (U ⨯ V) :=
  NatIso.ofComponents (fun W => Equiv.toIso
    { toFun := fun p => prod.lift p.1 p.2
      invFun := fun c => (c ≫ prod.fst, c ≫ prod.snd)
      left_inv := fun p => Prod.ext (prod.lift_fst _ _) (prod.lift_snd _ _)
      right_inv := fun c => by
        apply Limits.prod.hom_ext
        · exact prod.lift_fst _ _
        · exact prod.lift_snd _ _ }) (by
    intro W W' f
    ext p
    change prod.lift ((yoneda.obj U ⊗ yoneda.obj V).map f p).1
        ((yoneda.obj U ⊗ yoneda.obj V).map f p).2 = f.unop ≫ prod.lift p.1 p.2
    erw [Monoidal.tensorObj_map, tensor_apply]
    change prod.lift (f.unop ≫ p.1) (f.unop ≫ p.2) = f.unop ≫ prod.lift p.1 p.2
    apply Limits.prod.hom_ext <;>
      simp only [Category.assoc, prod.lift_fst, prod.lift_snd])

lemma yonedaTensorIso_inv_app_apply {E : Type u} [SmallCategory E] [HasFiniteProducts E] (U V : E)
    {W : E} (c : W ⟶ U ⨯ V) :
    (yonedaTensorIso U V).inv.app (op W) c = (c ≫ prod.fst, c ≫ prod.snd) := rfl

noncomputable def tensorUnitIso (E : Type u) [SmallCategory E] [HasFiniteProducts E] :
    𝟙_ (Eᵒᵖ ⥤ Type u) ≅ yoneda.obj (⊤_ E) :=
  NatIso.ofComponents (fun W => Equiv.toIso
    { toFun := fun _ => terminal.from _
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun c => (terminal.hom_ext _ _) }) (by
    intro W W' f; ext p; apply terminal.hom_ext)

noncomputable def j (U V : C) : gS (S := S) U ⊗ gS V ≅ gS (U ⨯ V) :=
  freeμIso (yoneda.obj U) (yoneda.obj V) ≪≫ (free (S ⋙ forget₂ CommRingCat RingCat)).mapIso (yonedaTensorIso U V)

noncomputable def j₀ : 𝟙_ (PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat RingCat)) ≅ gS (S := S) (⊤_ C) :=
  freeεIso ≪≫ (free (S ⋙ forget₂ CommRingCat RingCat)).mapIso (tensorUnitIso C)

noncomputable def r (U V : C) : gR (R := R) (F.obj (U ⨯ V)) ≅ gR (F.obj U) ⊗ gR (F.obj V) :=
  (free (R ⋙ forget₂ CommRingCat RingCat)).mapIso (yoneda.mapIso (PreservesLimitPair.iso F U V)) ≪≫
    ((free (R ⋙ forget₂ CommRingCat RingCat)).mapIso (yonedaTensorIso (F.obj U) (F.obj V))).symm ≪≫
    (freeμIso (yoneda.obj (F.obj U)) (yoneda.obj (F.obj V))).symm

noncomputable def r₀ : gR (R := R) (F.obj (⊤_ C)) ≅ 𝟙_ _ :=
  (free (R ⋙ forget₂ CommRingCat RingCat)).mapIso (yoneda.mapIso (PreservesTerminal.iso F)) ≪≫
    ((free (R ⋙ forget₂ CommRingCat RingCat)).mapIso (tensorUnitIso D)).symm ≪≫ freeεIso.symm

omit [HasFiniteProducts C] [HasFiniteProducts D] [PreservesFiniteProducts F] in
lemma pf_μ_app_tmul (M N : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) (W : C)
    (m : M.obj (op (F.obj W))) (n : N.obj (op (F.obj W))) :
    DFunLike.coe (α := (((pf F φ).obj M).obj (op W) ⊗ ((pf F φ).obj N).obj (op W) :))
      (β := fun _ => ((pf F φ).obj (M ⊗ N)).obj (op W))
      ((μ (pf F φ) M N).app (op W)).hom ((show ((pf F φ).obj M).obj (op W) from m) ⊗ₜ[S.obj (op W)]
        (show ((pf F φ).obj N).obj (op W) from n)) = m ⊗ₜ[R.obj (op (F.obj W))] n := by
  change DFunLike.coe (α := (((pf F φ).obj M).obj (op W) ⊗ ((pf F φ).obj N).obj (op W) :))
      (β := fun _ => ((pf F φ).obj (M ⊗ N)).obj (op W))
    ((μ (restrictScalars (ringCatHom (R := F.op ⋙ R) φ))
        ((pushforward₀OfCommRingCat F R).obj M) ((pushforward₀OfCommRingCat F R).obj N) ≫
      (restrictScalars (ringCatHom (R := F.op ⋙ R) φ)).map
        (μ (pushforward₀OfCommRingCat F R) M N)).app (op W)).hom ((show ((pf F φ).obj M).obj (op W)
          from m) ⊗ₜ[S.obj (op W)]
        (show ((pf F φ).obj N).obj (op W) from n)) = _
  erw [show μ (pushforward₀OfCommRingCat F R) M N = 𝟙 _ from rfl, CategoryTheory.Functor.map_id,
    Category.comp_id]
  exact ModuleCat.restrictScalars_μ_tmul (S := R.obj (op (F.obj W))) _ _ _ m n

omit [HasFiniteProducts D] [PreservesFiniteProducts F] in
lemma keyL (U V : C) :
    ((j (S := S) U V).inv ≫ ((u₂ F φ U ⊗ₘ u₂ F φ V) ≫
      μ (pf F φ) (gR (F.obj U)) (gR (F.obj V)))).app (op (U ⨯ V)) (ModuleCat.freeMk (𝟙 (U ⨯ V))) =
    (ModuleCat.freeMk (F.map prod.fst) ⊗ₜ[R.obj (op (F.obj (U ⨯ V)))]
      ModuleCat.freeMk (F.map prod.snd) :
      ((gR (R := R) (F.obj U)).obj (op (F.obj (U ⨯ V))) ⊗
        (gR (R := R) (F.obj V)).obj (op (F.obj (U ⨯ V))) :)) := by
  change (μ (pf F φ) (gR (F.obj U)) (gR (F.obj V))).app (op (U ⨯ V))
    (((u₂ F φ U ⊗ₘ u₂ F φ V).app (op (U ⨯ V)))
      ((freeμIso (yoneda.obj U) (yoneda.obj V)).inv.app (op (U ⨯ V))
        (((free (S ⋙ forget₂ CommRingCat RingCat)).map (yonedaTensorIso U V).inv).app (op (U ⨯ V))
          (ModuleCat.freeMk (𝟙 (U ⨯ V)))))) = _
  erw [free_map_app_freeMk, yonedaTensorIso_inv_app_apply, freeμIso_inv_app_freeMk]
  erw [tensorHom_app_tmul]
  erw [u₂_app_freeMk, u₂_app_freeMk]
  erw [pf_μ_app_tmul]
  simp only [Category.id_comp]
  rfl

lemma keyR (U V : C) :
    (u₂ F φ (U ⨯ V) ≫ (pf F φ).map (r (R := R) F U V).hom).app (op (U ⨯ V))
      (ModuleCat.freeMk (𝟙 (U ⨯ V))) =
    (ModuleCat.freeMk (F.map prod.fst) ⊗ₜ[R.obj (op (F.obj (U ⨯ V)))]
      ModuleCat.freeMk (F.map prod.snd) :
      ((gR (R := R) (F.obj U)).obj (op (F.obj (U ⨯ V))) ⊗
        (gR (R := R) (F.obj V)).obj (op (F.obj (U ⨯ V))) :)) := by
  change ((pf F φ).map (r (R := R) F U V).hom).app (op (U ⨯ V))
    ((u₂ F φ (U ⨯ V)).app (op (U ⨯ V)) (ModuleCat.freeMk (𝟙 (U ⨯ V)))) = _
  erw [u₂_app_freeMk]
  erw [pushforward_map_app_apply]
  change (freeμIso (yoneda.obj (F.obj U)) (yoneda.obj (F.obj V))).inv.app (op (F.obj (U ⨯ V)))
    (((free (R ⋙ forget₂ CommRingCat RingCat)).map (yonedaTensorIso (F.obj U) (F.obj V)).inv).app (op (F.obj (U ⨯ V)))
      (((free (R ⋙ forget₂ CommRingCat RingCat)).map (yoneda.map (PreservesLimitPair.iso F U V).hom)).app (op (F.obj (U ⨯ V)))
        (ModuleCat.freeMk (F.map (𝟙 (U ⨯ V)))))) = _
  erw [free_map_app_freeMk, free_map_app_freeMk, yonedaTensorIso_inv_app_apply,
    freeμIso_inv_app_freeMk]
  change ModuleCat.freeMk ((F.map (𝟙 (U ⨯ V)) ≫ (PreservesLimitPair.iso F U V).hom) ≫ prod.fst)
      ⊗ₜ[R.obj (op (F.obj (U ⨯ V)))]
    ModuleCat.freeMk ((F.map (𝟙 (U ⨯ V)) ≫ (PreservesLimitPair.iso F U V).hom) ≫ prod.snd) = _
  simp only [CategoryTheory.Functor.map_id, Category.id_comp,
    PreservesLimitPair.iso_hom, prodComparison_fst, prodComparison_snd]
  rfl

lemma key_δ (U V : C) :
    (j (S := S) U V).inv ≫ ((u₂ F φ U ⊗ₘ u₂ F φ V) ≫
      μ (pf F φ) (gR (F.obj U)) (gR (F.obj V))) =
      u₂ F φ (U ⨯ V) ≫ (pf F φ).map (r (R := R) F U V).hom := by
  apply freeYonedaEquiv.injective
  rw [freeYonedaEquiv_apply', freeYonedaEquiv_apply', keyL, keyR]

lemma δ_gS_comp (U V : C) :
    δ (pb F φ) (gS U) (gS V) ≫ ((e F φ U).hom ⊗ₘ (e F φ V).hom) =
      (pb F φ).map (j (S := S) U V).hom ≫ (e F φ (U ⨯ V)).hom ≫ (r (R := R) F U V).hom := by
  apply ((adj F φ).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  erw [Adjunction.leftAdjointOplaxMonoidal_δ, Equiv.apply_symm_apply]
  rw [Category.assoc, ← Functor.LaxMonoidal.μ_natural, tensorHom_comp_tensorHom_assoc,
    unit_comp_map_e_hom, unit_comp_map_e_hom,
    Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_unit, unit_comp_map_e_hom,
    ← cancel_epi (j (S := S) U V).inv, Iso.inv_hom_id_assoc]
  exact key_δ F φ U V

instance isIso_δ_gS (U V : C) : IsIso (δ (pb F φ) (gS U) (gS V)) := by
  have h : δ (pb F φ) (gS U) (gS V) =
      ((pb F φ).map (j (S := S) U V).hom ≫ (e F φ (U ⨯ V)).hom ≫ (r (R := R) F U V).hom) ≫
        inv ((e F φ U).hom ⊗ₘ (e F φ V).hom) := by
    rw [← δ_gS_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [h]
  infer_instance

omit [HasFiniteProducts C] [HasFiniteProducts D] [PreservesFiniteProducts F] in
lemma isIso_app_of_freeYoneda {ℬ : Type*} [Category ℬ]
    {H₁ H₂ : PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat RingCat) ⥤ ℬ}
    [PreservesColimitsOfSize.{u, u} H₁] [PreservesColimitsOfSize.{u, u} H₂] (τ : H₁ ⟶ H₂)
    (h : ∀ U : C, IsIso (τ.app (gS U))) (M : PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat RingCat)) : IsIso (τ.app M) := by
  have hcop : ∀ (N : PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat RingCat)), IsIso (τ.app N.freeYonedaCoproduct) := fun N =>
    isIso_app_of_isColimit τ (coproductIsCoproduct (Elements.freeYoneda (M := N)))
      (fun m => h m.as.1.unop)
  have : PreservesColimitsOfSize.{0, 0} H₁ := preservesSmallestColimits_of_preservesColimits H₁
  have : PreservesColimitsOfSize.{0, 0} H₂ := preservesSmallestColimits_of_preservesColimits H₂
  exact isIso_app_of_isColimit τ M.isColimitFreeYonedaCoproductsCokernelCofork
    (by rintro (_ | _) <;> exact hcop _)

instance : PreservesColimitsOfSize.{u, u} (pb F φ) := (adj F φ).leftAdjoint_preservesColimits

instance isIso_δ (A B : PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat RingCat)) : IsIso (δ (pb F φ) A B) := by
  have h1 : ∀ (U : C) (B : PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat RingCat)), IsIso (δ (pb F φ) (gS U) B) := fun U => by
    let σ : tensorLeft (gS (S := S) U) ⋙ pb F φ ⟶ pb F φ ⋙ tensorLeft ((pb F φ).obj (gS U)) :=
      { app := fun B => δ (pb F φ) (gS U) B
        naturality := fun B B' g => (δ_natural_right (pb F φ) (gS U) g).symm }
    exact isIso_app_of_freeYoneda (S := S) σ (fun V => isIso_δ_gS F φ U V)
  let τ : tensorRight B ⋙ pb F φ ⟶ pb F φ ⋙ tensorRight ((pb F φ).obj B) :=
    { app := fun A => δ (pb F φ) A B
      naturality := fun A A' f => (δ_natural_left (pb F φ) f B).symm }
  exact isIso_app_of_freeYoneda (S := S) τ (fun U => h1 U B) A

omit [HasFiniteProducts D] [PreservesFiniteProducts F] in
lemma keyL₀ : ((j₀ (S := S)).inv ≫ ε (pf F φ)).app (op (⊤_ C))
      (ModuleCat.freeMk (𝟙 (⊤_ C))) = (1 : R.obj (op (F.obj (⊤_ C)))) := by
  change (ε (pf F φ)).app (op (⊤_ C)) ((freeεIso (R := S)).inv.app (op (⊤_ C))
    (((free (S ⋙ forget₂ CommRingCat RingCat)).map (tensorUnitIso C).inv).app (op (⊤_ C)) (ModuleCat.freeMk (𝟙 (⊤_ C))))) = _
  erw [free_map_app_freeMk]
  erw [ModuleCat.FreeMonoidal.εIso_inv_freeMk]
  change (ε (restrictScalars (ringCatHom (R := F.op ⋙ R) φ)) ≫
      (restrictScalars (ringCatHom (R := F.op ⋙ R) φ)).map
        (ε (pushforward₀OfCommRingCat F R))).app (op (⊤_ C)) (1 : S.obj (op (⊤_ C))) = _
  erw [show ε (pushforward₀OfCommRingCat F R) = 𝟙 _ from rfl, CategoryTheory.Functor.map_id,
    Category.comp_id]
  erw [ModuleCat.restrictScalars_η]
  exact (φ.app (op (⊤_ C))).hom.map_one

lemma keyR₀ : (u₂ F φ (⊤_ C) ≫ (pf F φ).map (r₀ (R := R) F).hom).app (op (⊤_ C))
      (ModuleCat.freeMk (𝟙 (⊤_ C))) = (1 : R.obj (op (F.obj (⊤_ C)))) := by
  change ((pf F φ).map (r₀ (R := R) F).hom).app (op (⊤_ C))
    ((u₂ F φ (⊤_ C)).app (op (⊤_ C)) (ModuleCat.freeMk (𝟙 (⊤_ C)))) = _
  erw [u₂_app_freeMk]
  erw [pushforward_map_app_apply]
  change (freeεIso (R := R)).inv.app (op (F.obj (⊤_ C)))
    (((free (R ⋙ forget₂ CommRingCat RingCat)).map (tensorUnitIso D).inv).app (op (F.obj (⊤_ C)))
      (((free (R ⋙ forget₂ CommRingCat RingCat)).map (yoneda.map (PreservesTerminal.iso F).hom)).app (op (F.obj (⊤_ C)))
        (ModuleCat.freeMk (F.map (𝟙 (⊤_ C)))))) = _
  erw [free_map_app_freeMk, free_map_app_freeMk]
  exact ModuleCat.FreeMonoidal.εIso_inv_freeMk _ _

lemma key_η : (j₀ (S := S)).inv ≫ ε (pf F φ) = u₂ F φ (⊤_ C) ≫ (pf F φ).map (r₀ (R := R) F).hom :=
  by
  apply freeYonedaEquiv.injective
  rw [freeYonedaEquiv_apply', freeYonedaEquiv_apply', keyL₀, keyR₀]

lemma η_eq : η (pb F φ) = (pb F φ).map (j₀ (S := S)).hom ≫ (e F φ (⊤_ C)).hom ≫ (r₀ (R := R) F).hom
  := by
  apply ((adj F φ).homEquiv _ _).injective
  erw [Adjunction.leftAdjointOplaxMonoidal_η, Equiv.apply_symm_apply]
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_unit, unit_comp_map_e_hom,
    ← cancel_epi (j₀ (S := S)).inv, Iso.inv_hom_id_assoc]
  exact key_η F φ

instance isIso_η : IsIso (η (pb F φ)) := by rw [η_eq]; infer_instance

noncomputable instance pullback_monoidal : (pb F φ).Monoidal := Functor.Monoidal.ofOplaxMonoidal _

end PullbackMonoidal

noncomputable instance pullback_monoidal' {C D : Type u} [SmallCategory C] [SmallCategory D]
    [HasFiniteProducts C] [HasFiniteProducts D] (F : C ⥤ D) [PreservesFiniteProducts F]
    {R : Dᵒᵖ ⥤ CommRingCat.{u}} {S : Cᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ F.op ⋙ R) :
    (pullback (R := R ⋙ forget₂ _ _) (ringCatHom φ)).Monoidal :=
  PullbackMonoidal.pullback_monoidal F φ

end PresheafOfModules

end Src_DotTwoNeronPort159
