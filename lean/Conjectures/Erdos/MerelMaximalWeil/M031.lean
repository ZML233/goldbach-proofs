import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Algebra.GroupWithZero.Action.Pi
import Mathlib.Algebra.Module.SpanRank
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Logic.Function.Coequalizer
import Mathlib.RingTheory.Extension.Presentation.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Ring.RingNF
import Conjectures.Erdos.MerelMaximalWeil.M008
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M019
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M023
import Conjectures.Erdos.MerelMaximalWeil.M120

section Src_DotTwoChevalleyPort023

section ProofImplementation

open Polynomial
open scoped TensorProduct

namespace AlgebraicCurves.Foundations.Polynomial.Proofs.SeparableAbsoluteIrreducibility

namespace P2mAbsIrred

universe u v

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] {d : ℕ}

section StageA

variable (x : Fin d → L) (hx : AlgebraicIndependent K x) (y : L)
  (F : (MvPolynomial (Fin d) K)[X]) (hFm : F.Monic)
  (hFirr : Irreducible (F.map (algebraMap (MvPolynomial (Fin d) K)
    (FractionRing (MvPolynomial (Fin d) K)))))
  (hroot : F.eval₂ (MvPolynomial.aeval x : MvPolynomial (Fin d) K →ₐ[K] L).toRingHom y = 0)

include hx hFm hFirr hroot in
lemma dvd_of_eval₂_eq_zero (G : (MvPolynomial (Fin d) K)[X])
    (hG : G.eval₂ (MvPolynomial.aeval x : MvPolynomial (Fin d) K →ₐ[K] L).toRingHom y = 0) :
    F ∣ G := by
  classical
  set P := MvPolynomial (Fin d) K
  set M₀ := FractionRing (MvPolynomial (Fin d) K)
  set φ : P →+* L := (MvPolynomial.aeval x : P →ₐ[K] L).toRingHom with hφ
  have hφinj : Function.Injective φ := hx
  let ψ : M₀ →+* L := IsFractionRing.lift hφinj
  let : Algebra M₀ L := ψ.toAlgebra
  have hψalg : ∀ p : P, ψ (algebraMap P M₀ p) = φ p := fun p => IsFractionRing.lift_algebraMap
    hφinj p
  have hψcomp : ψ.comp (algebraMap P M₀) = φ := RingHom.ext hψalg
  have haevalF : Polynomial.aeval y (F.map (algebraMap P M₀)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, RingHom.algebraMap_toAlgebra, hψcomp]
    exact hroot
  have hmin : F.map (algebraMap P M₀) = minpoly M₀ y :=
    minpoly.eq_of_irreducible_of_monic hFirr haevalF (hFm.map _)
  set Rm := G %ₘ F with hRm
  have hRm0 : Rm.eval₂ φ y = 0 := by
    have h := Polynomial.modByMonic_add_div G F
    have := congrArg (fun H : P[X] => H.eval₂ φ y) h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul] at this
    rw [hroot, zero_mul, add_zero, hG] at this
    exact this
  have hRmmap : Polynomial.aeval y (Rm.map (algebraMap P M₀)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, RingHom.algebraMap_toAlgebra, hψcomp]
    exact hRm0
  have hRmzero : Rm.map (algebraMap P M₀) = 0 := by
    by_contra hne
    have h1 := minpoly.degree_le_of_ne_zero (A := M₀) (x := y) hne hRmmap
    rw [← hmin, Polynomial.degree_map_eq_of_injective (IsFractionRing.injective P M₀),
      Polynomial.degree_map_eq_of_injective (IsFractionRing.injective P M₀)] at h1
    have h2 : Rm.degree < F.degree := Polynomial.degree_modByMonic_lt G hFm
    exact absurd h1 (not_le.mpr h2)
  have hRm00 : Rm = 0 :=
    (Polynomial.map_injective _ (IsFractionRing.injective P M₀))
      (by rw [hRmzero, Polynomial.map_zero])
  exact (Polynomial.modByMonic_eq_zero_iff_dvd hFm).mp hRm00

end StageA

section StageB

variable (K) in

abbrev Kb : Type u := AlgebraicClosure K

def H (F : (MvPolynomial (Fin d) K)[X]) : Type u :=
  (MvPolynomial (Fin d) K)[X] ⧸ Ideal.span {F}

noncomputable scoped instance instCommRingH (F : (MvPolynomial (Fin d) K)[X]) : CommRing (H F) := by
  unfold H; infer_instance

noncomputable scoped instance instAlgebraH (F : (MvPolynomial (Fin d) K)[X]) : Algebra K (H F) := by
  unfold H; infer_instance

noncomputable def mkH (F : (MvPolynomial (Fin d) K)[X]) : (MvPolynomial (Fin d) K)[X] →ₐ[K] H F :=
  Ideal.Quotient.mkₐ K (Ideal.span {F})

lemma mkH_surjective (F : (MvPolynomial (Fin d) K)[X]) : Function.Surjective (mkH F) :=
  Ideal.Quotient.mk_surjective

lemma mkH_eq_zero_iff (F G : (MvPolynomial (Fin d) K)[X]) : mkH F G = 0 ↔ F ∣ G := by
  change Ideal.Quotient.mk (Ideal.span {F}) G = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

lemma mkH_self (F : (MvPolynomial (Fin d) K)[X]) : mkH F F = 0 :=
  (mkH_eq_zero_iff F F).mpr dvd_rfl

noncomputable def liftH (F : (MvPolynomial (Fin d) K)[X]) {B : Type*} [CommRing B] [Algebra K B]
    (f : (MvPolynomial (Fin d) K)[X] →ₐ[K] B) (hf : f F = 0) : H F →ₐ[K] B :=
  Ideal.Quotient.liftₐ (Ideal.span {F}) f (by
    intro G hG
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hG
    rw [map_mul, hf, mul_zero])

lemma liftH_mkH (F : (MvPolynomial (Fin d) K)[X]) {B : Type*} [CommRing B] [Algebra K B]
    (f : (MvPolynomial (Fin d) K)[X] →ₐ[K] B) (hf : f F = 0) (G : (MvPolynomial (Fin d) K)[X]) :
    liftH F f hf (mkH F G) = f G :=
  rfl

noncomputable def Fb (F : (MvPolynomial (Fin d) K)[X]) : (MvPolynomial (Fin d) (Kb K))[X] :=
  F.map (MvPolynomial.map (algebraMap K (Kb K)))

def Qb (F : (MvPolynomial (Fin d) K)[X]) : Type u :=
  (MvPolynomial (Fin d) (Kb K))[X] ⧸ Ideal.span {Fb F}

noncomputable scoped instance instCommRingQb (F : (MvPolynomial (Fin d) K)[X]) : CommRing (Qb F) :=
  by
  unfold Qb; infer_instance

noncomputable scoped instance instAlgebraQb (F : (MvPolynomial (Fin d) K)[X]) : Algebra (Kb K) (Qb
  F) := by
  unfold Qb; infer_instance

noncomputable scoped instance instAlgebraQbK (F : (MvPolynomial (Fin d) K)[X]) : Algebra K (Qb F)
  := by
  unfold Qb; infer_instance

scoped instance instIsScalarTowerQb (F : (MvPolynomial (Fin d) K)[X]) : IsScalarTower K (Kb K) (Qb
  F) := by
  unfold Qb; infer_instance

noncomputable def mkQ (F : (MvPolynomial (Fin d) K)[X]) :
    (MvPolynomial (Fin d) (Kb K))[X] →ₐ[Kb K] Qb F :=
  Ideal.Quotient.mkₐ (Kb K) (Ideal.span {Fb F})

lemma mkQ_surjective (F : (MvPolynomial (Fin d) K)[X]) : Function.Surjective (mkQ F) :=
  Ideal.Quotient.mk_surjective

lemma mkQ_eq_zero_iff (F : (MvPolynomial (Fin d) K)[X]) (G : (MvPolynomial (Fin d) (Kb K))[X]) :
    mkQ F G = 0 ↔ Fb F ∣ G := by
  change Ideal.Quotient.mk (Ideal.span {Fb F}) G = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

noncomputable def liftQ (F : (MvPolynomial (Fin d) K)[X]) {B : Type*} [CommRing B] [Algebra (Kb K)
  B]
    (f : (MvPolynomial (Fin d) (Kb K))[X] →ₐ[Kb K] B) (hf : f (Fb F) = 0) : Qb F →ₐ[Kb K] B :=
  Ideal.Quotient.liftₐ (Ideal.span {Fb F}) f (by
    intro G hG
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hG
    rw [map_mul, hf, mul_zero])

lemma liftQ_mkQ (F : (MvPolynomial (Fin d) K)[X]) {B : Type*} [CommRing B] [Algebra (Kb K) B]
    (f : (MvPolynomial (Fin d) (Kb K))[X] →ₐ[Kb K] B) (hf : f (Fb F) = 0)
    (G : (MvPolynomial (Fin d) (Kb K))[X]) :
    liftQ F f hf (mkQ F G) = f G :=
  rfl

noncomputable def evalXY (x : Fin d → L) (y : L) : (MvPolynomial (Fin d) K)[X] →ₐ[K] L :=
  Polynomial.aevalTower (MvPolynomial.aeval x) y

lemma evalXY_apply (x : Fin d → L) (y : L) (G : (MvPolynomial (Fin d) K)[X]) :
    evalXY x y G = G.eval₂ (MvPolynomial.aeval x : MvPolynomial (Fin d) K →ₐ[K] L).toRingHom y :=
  rfl

noncomputable def jH (x : Fin d → L) (y : L) (F : (MvPolynomial (Fin d) K)[X])
    (hroot : F.eval₂ (MvPolynomial.aeval x : MvPolynomial (Fin d) K →ₐ[K] L).toRingHom y = 0) :
    H F →ₐ[K] L :=
  liftH F (evalXY x y) hroot

lemma jH_mkH (x : Fin d → L) (y : L) (F : (MvPolynomial (Fin d) K)[X])
    (hroot : F.eval₂ (MvPolynomial.aeval x : MvPolynomial (Fin d) K →ₐ[K] L).toRingHom y = 0)
    (G : (MvPolynomial (Fin d) K)[X]) :
    jH x y F hroot (mkH F G) =
      G.eval₂ (MvPolynomial.aeval x : MvPolynomial (Fin d) K →ₐ[K] L).toRingHom y :=
  rfl

lemma jH_injective (x : Fin d → L) (hx : AlgebraicIndependent K x) (y : L)
    (F : (MvPolynomial (Fin d) K)[X]) (hFm : F.Monic)
    (hFirr : Irreducible (F.map (algebraMap (MvPolynomial (Fin d) K)
      (FractionRing (MvPolynomial (Fin d) K)))))
    (hroot : F.eval₂ (MvPolynomial.aeval x : MvPolynomial (Fin d) K →ₐ[K] L).toRingHom y = 0) :
    Function.Injective (jH x y F hroot) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨G, rfl⟩ := mkH_surjective F a
  rw [jH_mkH] at ha
  exact (mkH_eq_zero_iff F G).mpr (dvd_of_eval₂_eq_zero x hx y F hFm hFirr hroot G ha)

local instance localRightAlgebra {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [CommSemiring B] [Algebra R B] : Algebra B (TensorProduct R A B) :=
  Algebra.TensorProduct.rightAlgebra

noncomputable def θP (F : (MvPolynomial (Fin d) K)[X]) :
    MvPolynomial (Fin d) (Kb K) →ₐ[Kb K] H F ⊗[K] Kb K :=
  MvPolynomial.aeval fun i => (mkH F (Polynomial.C (MvPolynomial.X i))) ⊗ₜ[K] (1 : Kb K)

noncomputable def Θ₀ (F : (MvPolynomial (Fin d) K)[X]) :
    (MvPolynomial (Fin d) (Kb K))[X] →ₐ[Kb K] H F ⊗[K] Kb K :=
  Polynomial.aevalTower (θP F) ((mkH F Polynomial.X) ⊗ₜ[K] (1 : Kb K))

lemma θP_map (F : (MvPolynomial (Fin d) K)[X]) (p : MvPolynomial (Fin d) K) :
    θP F (MvPolynomial.map (algebraMap K (Kb K)) p) = (mkH F (Polynomial.C p)) ⊗ₜ[K] (1 : Kb K) :=
      by
  have key : ((θP F : MvPolynomial (Fin d) (Kb K) →+* H F ⊗[K] Kb K).comp
      (MvPolynomial.map (algebraMap K (Kb K)))) =
      ((Algebra.TensorProduct.includeLeft (S := K) : H F →ₐ[K] H F ⊗[K] Kb K).toRingHom.comp
        ((mkH F : (MvPolynomial (Fin d) K)[X] →+* H F).comp Polynomial.C)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_C, AlgHom.coe_toRingHom,
        MvPolynomial.algHom_C, AlgHom.toRingHom_eq_coe, Algebra.TensorProduct.includeLeft_apply]
      rw [Algebra.TensorProduct.right_algebraMap_apply]
      have h1 : (mkH F) (Polynomial.C (MvPolynomial.C c)) = algebraMap K (H F) c :=
        (mkH F).commutes c
      rw [h1, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ←
        TensorProduct.smul_tmul]
    · intro i
      simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_X, AlgHom.coe_toRingHom,
        AlgHom.toRingHom_eq_coe, Algebra.TensorProduct.includeLeft_apply]
      rw [θP, MvPolynomial.aeval_X]
  exact congrArg (fun f => f p) key |> fun h => by simpa using h

lemma Θ₀_map (F G : (MvPolynomial (Fin d) K)[X]) :
    Θ₀ F (G.map (MvPolynomial.map (algebraMap K (Kb K)))) = (mkH F G) ⊗ₜ[K] (1 : Kb K) := by
  have key : ((Θ₀ F : (MvPolynomial (Fin d) (Kb K))[X] →+* H F ⊗[K] Kb K).comp
      (Polynomial.mapRingHom (MvPolynomial.map (algebraMap K (Kb K))))) =
      ((Algebra.TensorProduct.includeLeft (S := K) : H F →ₐ[K] H F ⊗[K] Kb K).toRingHom.comp
        (mkH F : (MvPolynomial (Fin d) K)[X] →+* H F)) := by
    apply Polynomial.ringHom_ext
    · intro q
      simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
        AlgHom.coe_toRingHom, AlgHom.toRingHom_eq_coe, Algebra.TensorProduct.includeLeft_apply]
      rw [Θ₀, Polynomial.aevalTower_C, θP_map]
    · simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
        AlgHom.coe_toRingHom, AlgHom.toRingHom_eq_coe, Algebra.TensorProduct.includeLeft_apply]
      rw [Θ₀, Polynomial.aevalTower_X]
  have := congrArg (fun f => f G) key
  simpa using this

lemma Θ₀_Fb (F : (MvPolynomial (Fin d) K)[X]) : Θ₀ F (Fb F) = 0 := by
  rw [Fb, Θ₀_map, mkH_self, TensorProduct.zero_tmul]

noncomputable def Θ (F : (MvPolynomial (Fin d) K)[X]) : Qb F →ₐ[Kb K] H F ⊗[K] Kb K :=
  liftQ F (Θ₀ F) (Θ₀_Fb F)

noncomputable def lam₁ (F : (MvPolynomial (Fin d) K)[X]) : H F →ₐ[K] Qb F :=
  liftH F (((mkQ F).restrictScalars K).comp
    (Polynomial.mapAlgHom (MvPolynomial.mapAlgHom (Algebra.ofId K (Kb K))))) (by
      change mkQ F ((Polynomial.mapAlgHom (MvPolynomial.mapAlgHom (Algebra.ofId K (Kb K)))) F) = 0
      rw [mkQ_eq_zero_iff]
      refine ⟨1, ?_⟩
      rw [mul_one, Polynomial.coe_mapAlgHom, Fb]
      rfl)

lemma lam₁_mkH (F G : (MvPolynomial (Fin d) K)[X]) :
    lam₁ F (mkH F G) = mkQ F (G.map (MvPolynomial.map (algebraMap K (Kb K)))) := by
  rw [lam₁, liftH_mkH]
  change mkQ F ((Polynomial.mapAlgHom (MvPolynomial.mapAlgHom (Algebra.ofId K (Kb K)))) G) = _
  rw [Polynomial.coe_mapAlgHom]
  rfl

noncomputable def Λ (F : (MvPolynomial (Fin d) K)[X]) : H F ⊗[K] Kb K →ₐ[K] Qb F :=
  Algebra.TensorProduct.lift (lam₁ F) ((Algebra.ofId (Kb K) (Qb F)).restrictScalars K)
    (fun _ _ => Commute.all _ _)

lemma Λ_tmul (F : (MvPolynomial (Fin d) K)[X]) (h : H F) (b : Kb K) :
    Λ F (h ⊗ₜ[K] b) = lam₁ F h * algebraMap (Kb K) (Qb F) b := by
  rw [Λ, Algebra.TensorProduct.lift_tmul]
  rfl

lemma algebraMap_Qb (F : (MvPolynomial (Fin d) K)[X]) (b : Kb K) :
    algebraMap (Kb K) (Qb F) b = mkQ F (Polynomial.C (MvPolynomial.C b)) :=
  ((mkQ F).commutes b).symm

lemma Λ_Θ (F : (MvPolynomial (Fin d) K)[X]) (a : Qb F) : Λ F (Θ F a) = a := by
  obtain ⟨G, rfl⟩ := mkQ_surjective F a
  rw [Θ, liftQ_mkQ]
  have key : ((Λ F : H F ⊗[K] Kb K →+* Qb F).comp
      (Θ₀ F : (MvPolynomial (Fin d) (Kb K))[X] →+* H F ⊗[K] Kb K)) =
      (mkQ F : (MvPolynomial (Fin d) (Kb K))[X] →+* Qb F) := by
    apply Polynomial.ringHom_ext
    · intro q
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom]
      rw [Θ₀, Polynomial.aevalTower_C]
      revert q
      rw [← funext_iff]
      change ⇑((Λ F : H F ⊗[K] Kb K →+* Qb F).comp (θP F : MvPolynomial (Fin d) (Kb K) →+* _)) =
        ⇑((mkQ F : (MvPolynomial (Fin d) (Kb K))[X] →+* Qb F).comp Polynomial.C)
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro b
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom,
          MvPolynomial.algHom_C]
        rw [Algebra.TensorProduct.right_algebraMap_apply, Λ_tmul, map_one, one_mul, algebraMap_Qb]
      · intro i
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom]
        rw [θP, MvPolynomial.aeval_X, Λ_tmul, map_one, mul_one, lam₁_mkH, Polynomial.map_C,
          MvPolynomial.map_X]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom]
      rw [Θ₀, Polynomial.aevalTower_X, Λ_tmul, map_one, mul_one, lam₁_mkH, Polynomial.map_X]
  exact congrArg (fun f => f G) key

lemma Θ_injective (F : (MvPolynomial (Fin d) K)[X]) : Function.Injective (Θ F) := by
  intro a b hab
  rw [← Λ_Θ F a, ← Λ_Θ F b, hab]

noncomputable def Φ (x : Fin d → L) (y : L) (F : (MvPolynomial (Fin d) K)[X])
    (hroot : F.eval₂ (MvPolynomial.aeval x : MvPolynomial (Fin d) K →ₐ[K] L).toRingHom y = 0) :
    Qb F →+* L ⊗[K] Kb K :=
  ((Algebra.TensorProduct.map (jH x y F hroot) (AlgHom.id K (Kb K))).toRingHom).comp (Θ F).toRingHom

lemma Φ_injective (x : Fin d → L) (hx : AlgebraicIndependent K x) (y : L)
    (F : (MvPolynomial (Fin d) K)[X]) (hFm : F.Monic)
    (hFirr : Irreducible (F.map (algebraMap (MvPolynomial (Fin d) K)
      (FractionRing (MvPolynomial (Fin d) K)))))
    (hroot : F.eval₂ (MvPolynomial.aeval x : MvPolynomial (Fin d) K →ₐ[K] L).toRingHom y = 0) :
    Function.Injective (Φ x y F hroot) := by
  have h1 : Function.Injective (Algebra.TensorProduct.map (jH x y F hroot) (AlgHom.id K (Kb K))) :=
    by
    have := Module.Flat.rTensor_preserves_injective_linearMap (M := Kb K)
      ((jH x y F hroot).toLinearMap) (jH_injective x hx y F hFm hFirr hroot)
    intro a b hab
    apply this
    change Algebra.TensorProduct.map (jH x y F hroot) (AlgHom.id K (Kb K)) a =
      Algebra.TensorProduct.map (jH x y F hroot) (AlgHom.id K (Kb K)) b
    exact hab
  exact h1.comp (Θ_injective F)

lemma nilradical_Qb_isPrime (hsc : ∀ θ : L, IsSeparable K θ → θ ∈ (algebraMap K L).range)
    (x : Fin d → L) (hx : AlgebraicIndependent K x) (y : L)
    (F : (MvPolynomial (Fin d) K)[X]) (hFm : F.Monic)
    (hFirr : Irreducible (F.map (algebraMap (MvPolynomial (Fin d) K)
      (FractionRing (MvPolynomial (Fin d) K)))))
    (hroot : F.eval₂ (MvPolynomial.aeval x : MvPolynomial (Fin d) K →ₐ[K] L).toRingHom y = 0) :
    (nilradical (Qb F)).IsPrime := by
  let _ : (nilradical (L ⊗[K] Kb K)).IsPrime :=
    Algebra.TensorProduct.nilradical_isPrime_of_isAlgebraic_of_forall_isSeparable_mem_range
      K L (Kb K) hsc
  have heq : nilradical (Qb F) = (nilradical (L ⊗[K] Kb K)).comap (Φ x y F hroot) := by
    ext a
    rw [Ideal.mem_comap, mem_nilradical, mem_nilradical]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, by rw [← map_pow, hn, map_zero]⟩
    · rintro ⟨n, hn⟩
      refine ⟨n, Φ_injective x hx y F hFm hFirr hroot ?_⟩
      rw [map_pow, hn, map_zero]
  rw [heq]
  exact Ideal.comap_isPrime _ _

end StageB

section StageC

abbrev Mb (K : Type u) [Field K] (d : ℕ) : Type u := FractionRing (MvPolynomial (Fin d) (Kb K))

lemma separable_Fb (F : (MvPolynomial (Fin d) K)[X])
    (hFsep : (F.map (algebraMap (MvPolynomial (Fin d) K)
      (FractionRing (MvPolynomial (Fin d) K)))).Separable) :
    ((Fb F).map (algebraMap (MvPolynomial (Fin d) (Kb K)) (Mb K d))).Separable := by
  have hι : Function.Injective (MvPolynomial.map (σ := Fin d) (algebraMap K (Kb K))) :=
    MvPolynomial.map_injective _ (algebraMap K (Kb K)).injective
  have hinj : Function.Injective ((algebraMap (MvPolynomial (Fin d) (Kb K)) (Mb K d)).comp
      (MvPolynomial.map (algebraMap K (Kb K)))) :=
    (IsFractionRing.injective (MvPolynomial (Fin d) (Kb K)) (Mb K d)).comp hι
  obtain ⟨τ, hτ⟩ : ∃ τ : FractionRing (MvPolynomial (Fin d) K) →+* Mb K d,
      τ.comp (algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K))) =
        (algebraMap (MvPolynomial (Fin d) (Kb K)) (Mb K d)).comp
          (MvPolynomial.map (algebraMap K (Kb K))) :=
    ⟨IsFractionRing.lift hinj, by
      apply RingHom.ext
      intro p
      rw [RingHom.comp_apply, RingHom.comp_apply, IsFractionRing.lift_algebraMap]
      rfl⟩
  have : (Fb F).map (algebraMap (MvPolynomial (Fin d) (Kb K)) (Mb K d)) =
      (F.map (algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)))).map τ
        := by
    rw [Fb, Polynomial.map_map, Polynomial.map_map, hτ]
  rw [this]
  exact hFsep.map

lemma isReduced_Qb (F : (MvPolynomial (Fin d) K)[X]) (hFm : F.Monic)
    (hFsep : (F.map (algebraMap (MvPolynomial (Fin d) K)
      (FractionRing (MvPolynomial (Fin d) K)))).Separable) :
    IsReduced (Qb F) := by
  classical
  have hsepb := separable_Fb F hFsep
  have hFbm : (Fb F).Monic := hFm.map _
  let _ : DecompositionMonoid (Mb K d)[X] := UniqueFactorizationMonoid.instDecompositionMonoid
  let _ : IsReduced ((Mb K d)[X] ⧸
      Ideal.span {(Fb F).map (algebraMap (MvPolynomial (Fin d) (Kb K)) (Mb K d))}) := by
    rw [← Ideal.isRadical_iff_quotient_reduced, ← isRadical_iff_span_singleton]
    exact hsepb.squarefree.isRadical
  let ρ : Qb F →+* (Mb K d)[X] ⧸
      Ideal.span {(Fb F).map (algebraMap (MvPolynomial (Fin d) (Kb K)) (Mb K d))} :=
    Ideal.quotientMap _ (Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin d) (Kb K)) (Mb K d)))
      (by
        rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Polynomial.coe_mapRingHom]
        exact Ideal.subset_span rfl)
  have hρ : Function.Injective ρ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨G, rfl⟩ := mkQ_surjective F a
    change Ideal.Quotient.mk _
      (Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin d) (Kb K)) (Mb K d)) G) = 0 at ha
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.coe_mapRingHom] at ha
    rw [mkQ_eq_zero_iff, ← Polynomial.modByMonic_eq_zero_iff_dvd hFbm]
    apply Polynomial.map_injective _ (IsFractionRing.injective (MvPolynomial (Fin d) (Kb K)) (Mb K
      d))
    rw [Polynomial.map_modByMonic _ hFbm, Polynomial.map_zero]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hFbm.map _)).mpr ha
  exact isReduced_of_injective ρ hρ

end StageC

section StageD

theorem main (hsc : ∀ θ : L, IsSeparable K θ → θ ∈ (algebraMap K L).range)
    (x : Fin d → L) (hx : AlgebraicIndependent K x) (y : L)
    (F : (MvPolynomial (Fin d) K)[X]) (hFm : F.Monic)
    (hFirr : Irreducible (F.map (algebraMap (MvPolynomial (Fin d) K)
      (FractionRing (MvPolynomial (Fin d) K)))))
    (hFsep : (F.map (algebraMap (MvPolynomial (Fin d) K)
      (FractionRing (MvPolynomial (Fin d) K)))).Separable)
    (hroot : F.eval₂ (MvPolynomial.aeval x : MvPolynomial (Fin d) K →ₐ[K] L).toRingHom y = 0) :
    Irreducible (F.map (MvPolynomial.map (algebraMap K (AlgebraicClosure K)))) := by
  change Irreducible (Fb F)
  have hFbm : (Fb F).Monic := hFm.map _
  let _ : IsReduced (Qb F) := isReduced_Qb F hFm hFsep
  have hprime : (nilradical (Qb F)).IsPrime := nilradical_Qb_isPrime hsc x hx y F hFm hFirr hroot
  have hnil : nilradical (Qb F) = ⊥ := nilradical_eq_zero (Qb F)
  rw [hnil] at hprime
  let _ : Nontrivial (Qb F) := by
    refine ⟨⟨0, 1, fun h => hprime.ne_top ?_⟩⟩
    rw [Ideal.eq_top_iff_one, ← h]
    exact Submodule.zero_mem _
  let _ : NoZeroDivisors (Qb F) := ⟨fun {a b} h =>
    (hprime.mem_or_mem (show a * b ∈ (⊥ : Ideal (Qb F)) by rw [h]; exact Submodule.zero_mem _)).imp
      (fun ha => (Submodule.mem_bot _).mp ha) (fun hb => (Submodule.mem_bot _).mp hb)⟩
  let hdom : IsDomain (Qb F) := NoZeroDivisors.to_isDomain _
  have hsp : (Ideal.span {Fb F}).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime (Ideal.span {Fb F})).mp hdom
  exact ((Ideal.span_singleton_prime hFbm.ne_zero).mp hsp).irreducible

end StageD

end P2mAbsIrred

universe u v
end AlgebraicCurves.Foundations.Polynomial.Proofs.SeparableAbsoluteIrreducibility

namespace Polynomial

open AlgebraicCurves.Foundations.Polynomial.Proofs.SeparableAbsoluteIrreducibility
open Polynomial
open scoped TensorProduct
universe u v

theorem irreducible_map_map_algebraicClosure_of_separable_of_forall_isSeparable_mem_range
    {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    (hsc : ∀ θ : L, IsSeparable K θ → θ ∈ (algebraMap K L).range)
    {d : ℕ} (x : Fin d → L) (hx : AlgebraicIndependent K x) (y : L)
    (F : Polynomial (MvPolynomial (Fin d) K)) (hFm : F.Monic)
    (hFirr : Irreducible (F.map (algebraMap (MvPolynomial (Fin d) K)
      (FractionRing (MvPolynomial (Fin d) K)))))
    (hFsep : (F.map (algebraMap (MvPolynomial (Fin d) K)
      (FractionRing (MvPolynomial (Fin d) K)))).Separable)
    (hroot : F.eval₂ (MvPolynomial.aeval x : MvPolynomial (Fin d) K →ₐ[K] L).toRingHom y = 0) :
    Irreducible (F.map (MvPolynomial.map (algebraMap K (AlgebraicClosure K)))) :=
  P2mAbsIrred.main hsc x hx y F hFm hFirr hFsep hroot
end Polynomial
end ProofImplementation

end Src_DotTwoChevalleyPort023

section Src_DotTwoNeronPort072

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace IsRegularLocalRing_spanFinrank_ker_add_ringKrullDim_eq

open IsLocalRing

noncomputable section

namespace RSMU

section CotImage

variable {A : Type*} [CommRing A] [IsLocalRing A]

def cotImage (K : Ideal A) : Submodule (ResidueField A) (CotangentSpace A) :=
  Submodule.span (ResidueField A)
    ((maximalIdeal A).toCotangent '' {m : ↥(maximalIdeal A) | (m : A) ∈ K})

theorem toCotangent_mem_cotImage {K : Ideal A} (m : ↥(maximalIdeal A)) (hm : (m : A) ∈ K) :
    (maximalIdeal A).toCotangent m ∈ cotImage K :=
  Submodule.subset_span ⟨m, hm, rfl⟩

theorem cotImage_mono {K K' : Ideal A} (h : K ≤ K') : cotImage K ≤ cotImage K' := by
  apply Submodule.span_mono
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨m, h hm, rfl⟩

theorem residue_smul_eq (c : A) (w : CotangentSpace A) : (residue A c) • w = c • w := by
  change (algebraMap A (ResidueField A) c) • w = c • w
  exact algebraMap_smul _ c w

theorem exists_eq_toCotangent_of_mem_cotImage {K : Ideal A} {w : CotangentSpace A} (hw : w ∈
  cotImage K) :
    ∃ m : ↥(maximalIdeal A), (m : A) ∈ K ∧ (maximalIdeal A).toCotangent m = w := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    exact ⟨m, hm, rfl⟩
  | zero => exact ⟨0, K.zero_mem, map_zero (maximalIdeal A).toCotangent⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, rfl⟩ := hx
    obtain ⟨m', hm', rfl⟩ := hy
    exact ⟨m + m', K.add_mem hm hm', map_add (maximalIdeal A).toCotangent m m'⟩
  | smul c x _ hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨c • m, ?_, ?_⟩
    · rw [Submodule.coe_smul, smul_eq_mul]; exact K.mul_mem_left c hm
    · rw [map_smul]
      exact (residue_smul_eq c _).symm

def cotSpan {ι : Type*} (z : ι → ↥(maximalIdeal A)) : Submodule (ResidueField A) (CotangentSpace A)
  :=
  Submodule.span (ResidueField A) (Set.range fun i => (maximalIdeal A).toCotangent (z i))

def idealSpan {ι : Type*} (z : ι → ↥(maximalIdeal A)) : Ideal A := Ideal.span (Set.range fun i =>
  (z i : A))

theorem idealSpan_le {ι : Type*} (z : ι → ↥(maximalIdeal A)) : idealSpan z ≤ maximalIdeal A := by
  rw [idealSpan, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact (z i).2

theorem exists_eq_toCotangent_of_mem_cotSpan {ι : Type*} {z : ι → ↥(maximalIdeal A)} {u :
  CotangentSpace A}
    (hu : u ∈ cotSpan z) :
    ∃ y : ↥(maximalIdeal A), (y : A) ∈ idealSpan z ∧ (maximalIdeal A).toCotangent y = u := by
  have hle : cotSpan z ≤ cotImage (idealSpan z) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact toCotangent_mem_cotImage (z i) (Ideal.subset_span ⟨i, rfl⟩)
  exact exists_eq_toCotangent_of_mem_cotImage (hle hu)

theorem cotSpan_sup_cotImage_eq_top {ι : Type*} (z : ι → ↥(maximalIdeal A)) (K : Ideal A)
    (h : maximalIdeal A ≤ idealSpan z ⊔ K) : cotSpan z ⊔ cotImage K = ⊤ := by
  rw [eq_top_iff]
  rintro w -
  obtain ⟨m, rfl⟩ := (maximalIdeal A).toCotangent_surjective w
  have hm : (m : A) ∈ idealSpan z ⊔ K := h m.2
  rw [Submodule.mem_sup] at hm
  obtain ⟨y, hy, kk, hk, hyk⟩ := hm
  have hy𝔪 : y ∈ maximalIdeal A := idealSpan_le z hy
  have hk𝔪 : kk ∈ maximalIdeal A := by
    have : kk = m - y := by rw [← hyk]; ring
    rw [this]; exact (maximalIdeal A).sub_mem m.2 hy𝔪
  have hsplit : m = ⟨y, hy𝔪⟩ + ⟨kk, hk𝔪⟩ := Subtype.ext hyk.symm
  rw [hsplit, map_add]
  refine Submodule.add_mem_sup ?_ (toCotangent_mem_cotImage _ hk)
  have hy' : (⟨y, hy𝔪⟩ : ↥(maximalIdeal A)) ∈ Submodule.span A (Set.range z) := by
    have hmap : Submodule.map (maximalIdeal A).subtype (Submodule.span A (Set.range z)) = idealSpan
      z := by
      rw [Submodule.map_span, idealSpan, ← Set.range_comp]
      rfl
    have : y ∈ Submodule.map (maximalIdeal A).subtype (Submodule.span A (Set.range z)) :=
      by rw [hmap]; exact hy
    obtain ⟨y', hy', hyy'⟩ := Submodule.mem_map.mp this
    have : y' = ⟨y, hy𝔪⟩ := Subtype.ext hyy'
    rw [← this]; exact hy'
  have hmap2 : Submodule.map (maximalIdeal A).toCotangent (Submodule.span A (Set.range z)) ≤
      (cotSpan z).restrictScalars A := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  exact hmap2 (Submodule.mem_map_of_mem hy')

theorem le_idealSpan_sup_of_cotSpan_sup_cotImage_eq_top [IsNoetherianRing A] {ι : Type*}
    (z : ι → ↥(maximalIdeal A)) (K : Ideal A) (h : cotSpan z ⊔ cotImage K = ⊤) :
    maximalIdeal A ≤ idealSpan z ⊔ K := by
  have h1 : (maximalIdeal A : Submodule A A) ≤ (idealSpan z ⊔ K) ⊔ maximalIdeal A • maximalIdeal A
    := by
    intro m hm
    have hw : (maximalIdeal A).toCotangent ⟨m, hm⟩ ∈ cotSpan z ⊔ cotImage K := by rw [h]; trivial
    rw [Submodule.mem_sup] at hw
    obtain ⟨u, hu, w, hw, huw⟩ := hw
    obtain ⟨mk, hmkK, rfl⟩ := exists_eq_toCotangent_of_mem_cotImage hw
    obtain ⟨y, hy, rfl⟩ := exists_eq_toCotangent_of_mem_cotSpan hu
    have hdiff : (maximalIdeal A).toCotangent (⟨m, hm⟩ - y - mk) = 0 := by
      rw [map_sub, map_sub, ← huw]; abel
    rw [Ideal.toCotangent_eq_zero] at hdiff
    have hsq : ((⟨m, hm⟩ - y - mk : ↥(maximalIdeal A)) : A) ∈ maximalIdeal A • maximalIdeal A := by
      rw [Submodule.coe_sub, Submodule.coe_sub] at hdiff ⊢
      simpa only [sq, Ideal.smul_eq_mul] using hdiff
    have : m = ((y : A) + (mk : A)) + ((⟨m, hm⟩ - y - mk : ↥(maximalIdeal A)) : A) := by
      simp only [Submodule.coe_sub]; ring
    rw [this]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup hy hmkK) hsq
  have hfg : (maximalIdeal A : Submodule A A).FG := IsNoetherian.noetherian _
  exact Submodule.le_of_le_smul_of_le_jacobson hfg
    (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge h1

end CotImage

section Helpers

variable {R : Type*} [CommRing R]

theorem spanFinrank_span_range_le {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ} (v : Fin n → M)
  :
    (Submodule.span R (Set.range v)).spanFinrank ≤ n := by
  classical
  have hr : Set.range v = ((Finset.univ.image v : Finset M) : Set M) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [hr]
  have hspan : (Submodule.span R (Finset.univ.image v : Set M)).spanFinrank ≤
      (Finset.univ.image v).card := by
    simpa only [Set.ncard_coe_finset] using
      Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet (Finset.univ.image v))
  exact hspan.trans (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin]))

theorem ringKrullDim_eq_natCast_iff [IsLocalRing R] (n : ℕ) :
    ringKrullDim R = n ↔ (maximalIdeal R).height = n := by
  rw [← maximalIdeal_height_eq_ringKrullDim]
  constructor
  · intro h; exact_mod_cast h
  · intro h; rw [h]; rfl

theorem ringKrullDim_le_natCast_iff [IsLocalRing R] (n : ℕ) :
    ringKrullDim R ≤ n ↔ (maximalIdeal R).height ≤ n := by
  rw [← maximalIdeal_height_eq_ringKrullDim]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

theorem natCast_le_ringKrullDim_iff [IsLocalRing R] (n : ℕ) :
    (n : WithBot ℕ∞) ≤ ringKrullDim R ↔ (n : ℕ∞) ≤ (maximalIdeal R).height := by
  rw [← maximalIdeal_height_eq_ringKrullDim]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

end Helpers

section Surjection

variable {A C : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [CommRing C] [IsLocalRing
  C]
  (g : A →+* C) (hg : Function.Surjective g)

include hg

omit [IsNoetherianRing A] hg in
theorem mem_maximalIdeal_of_map_mem {a : A} (ha : g a ∈ maximalIdeal C) : a ∈ maximalIdeal A := by
  rw [mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
  exact fun h => ha (h.map g)
omit [IsNoetherianRing A] in
theorem maximalIdeal_le_idealSpan_sup_ker {ι : Type*} (z : ι → ↥(maximalIdeal A))
    (h : maximalIdeal C ≤ Ideal.span (Set.range fun i => g (z i))) :
    maximalIdeal A ≤ idealSpan z ⊔ RingHom.ker g := by
  intro m hm
  have hgm : g m ∈ maximalIdeal C := by
    rw [← map_maximalIdeal_of_surjective g hg]; exact Ideal.mem_map_of_mem g hm
  have hspan : Ideal.span (Set.range fun i => g (z i)) = Ideal.map g (idealSpan z) := by
    rw [idealSpan, Ideal.map_span, ← Set.range_comp]; rfl
  have := h hgm
  rw [hspan, Ideal.mem_map_iff_of_surjective g hg] at this
  obtain ⟨y, hy, hgy⟩ := this
  have : m = y + (m - y) := by ring
  rw [this]
  refine Submodule.add_mem_sup hy ?_
  rw [RingHom.mem_ker, map_sub, hgy, sub_self]

theorem finrank_quotient_cotImage_le :
    Module.finrank (ResidueField A) (CotangentSpace A ⧸ cotImage (RingHom.ker g)) ≤
      (maximalIdeal C).spanFinrank := by
  have hfgC : (maximalIdeal C).FG := by
    rw [← map_maximalIdeal_of_surjective g hg]; exact Ideal.FG.map (IsNoetherian.noetherian
      (maximalIdeal A)) g
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_set_encard_eq_spanFinrank hfgC
  have hsfin : s.Finite := Set.finite_of_encard_eq_coe hs
  have := hsfin.fintype
  have hcard : Fintype.card s = (maximalIdeal C).spanFinrank := by
    have := Set.encard_eq_coe_toFinset_card s
    rw [hs] at this
    rw [← Set.toFinset_card]
    exact_mod_cast this.symm
  have hs𝔪 : ∀ c : s, Function.surjInv hg c ∈ maximalIdeal A := fun c =>
    mem_maximalIdeal_of_map_mem g (by
      rw [Function.surjInv_eq hg]
      have : (c : C) ∈ Submodule.span C s := Submodule.subset_span c.2
      rw [hspan] at this; exact this)
  let z : s → ↥(maximalIdeal A) := fun c => ⟨Function.surjInv hg c, hs𝔪 c⟩
  have hz : maximalIdeal C ≤ Ideal.span (Set.range fun i => g (z i)) := by
    have : (Set.range fun i => g (z i)) = s := by
      ext c; constructor
      · rintro ⟨i, rfl⟩; change g (Function.surjInv hg i) ∈ s; rw [Function.surjInv_eq hg]; exact
          i.2
      · intro hc; exact ⟨⟨c, hc⟩, Function.surjInv_eq hg c⟩
    rw [this]
    change maximalIdeal C ≤ Submodule.span C s
    rw [hspan]
  have htop := cotSpan_sup_cotImage_eq_top z (RingHom.ker g) (maximalIdeal_le_idealSpan_sup_ker g
    hg z hz)
  have hmap : Submodule.map (cotImage (RingHom.ker g)).mkQ (cotSpan z) = ⊤ := by
    rw [Submodule.map_mkQ_eq_top, sup_comm]; exact htop
  calc Module.finrank (ResidueField A) (CotangentSpace A ⧸ cotImage (RingHom.ker g))
      = Module.finrank (ResidueField A)
          (⊤ : Submodule (ResidueField A) (CotangentSpace A ⧸ cotImage (RingHom.ker g))) :=
        (finrank_top _ _).symm
    _ = Module.finrank (ResidueField A) (Submodule.map (cotImage (RingHom.ker g)).mkQ (cotSpan z))
      := by
        rw [hmap]
    _ ≤ Module.finrank (ResidueField A) (cotSpan z) := Submodule.finrank_map_le _ _
    _ ≤ Fintype.card s := finrank_range_le_card _
    _ = (maximalIdeal C).spanFinrank := hcard

theorem spanFinrank_maximalIdeal_le_finrank_quotient_cotImage :
    (maximalIdeal C).spanFinrank ≤
      Module.finrank (ResidueField A) (CotangentSpace A ⧸ cotImage (RingHom.ker g)) := by
  set W := cotImage (RingHom.ker g) with hW
  set t := Module.finrank (ResidueField A) (CotangentSpace A ⧸ W) with ht
  let bQ := Module.finBasis (ResidueField A) (CotangentSpace A ⧸ W)
  have hlift : ∀ i : Fin t, ∃ m : ↥(maximalIdeal A), W.mkQ ((maximalIdeal A).toCotangent m) = bQ i
    := by
    intro i
    obtain ⟨v, hv⟩ := W.mkQ_surjective (bQ i)
    obtain ⟨m, rfl⟩ := (maximalIdeal A).toCotangent_surjective v
    exact ⟨m, hv⟩
  choose m hm using hlift
  have hmap : Submodule.map W.mkQ (cotSpan m) = ⊤ := by
    rw [cotSpan, Submodule.map_span, ← Set.range_comp]
    have : (W.mkQ ∘ fun i => (maximalIdeal A).toCotangent (m i)) = bQ := by
      funext i; exact hm i
    rw [this, bQ.span_eq]
  have htop : cotSpan m ⊔ W = ⊤ := by
    rw [sup_comm, ← Submodule.map_mkQ_eq_top]; exact hmap
  have hle := le_idealSpan_sup_of_cotSpan_sup_cotImage_eq_top m (RingHom.ker g) htop
  have hC : maximalIdeal C = Ideal.span (Set.range fun i => g (m i)) := by
    apply le_antisymm
    · rw [← map_maximalIdeal_of_surjective g hg]
      refine (Ideal.map_mono hle).trans ?_
      rw [Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker g).mpr le_rfl, sup_bot_eq, idealSpan,
        Ideal.map_span,
        ← Set.range_comp]
      rfl
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [← map_maximalIdeal_of_surjective g hg]
      exact Ideal.mem_map_of_mem g (m i).2
  rw [hC]
  exact spanFinrank_span_range_le _

theorem spanFinrank_maximalIdeal_eq_finrank_quotient_cotImage :
    (maximalIdeal C).spanFinrank =
      Module.finrank (ResidueField A) (CotangentSpace A ⧸ cotImage (RingHom.ker g)) :=
  le_antisymm (spanFinrank_maximalIdeal_le_finrank_quotient_cotImage g hg)
    (finrank_quotient_cotImage_le g hg)

end Surjection

section Main

theorem main {A B : Type*} [CommRing A] [CommRing B] [IsRegularLocalRing A] [IsRegularLocalRing B]
    (f : A →+* B) (hf : Function.Surjective f) :
    ((RingHom.ker f).spanFinrank : WithBot ℕ∞) + ringKrullDim B = ringKrullDim A := by
  classical
  set I := RingHom.ker f with hI
  set a := (maximalIdeal A).spanFinrank with ha
  set b := (maximalIdeal B).spanFinrank with hb
  have hdimA : ringKrullDim A = a := IsRegularLocalRing.spanFinrank_maximalIdeal.symm
  have hdimB : ringKrullDim B = b := IsRegularLocalRing.spanFinrank_maximalIdeal.symm
  set W := cotImage I with hW
  have hfinV : Module.finrank (ResidueField A) (CotangentSpace A) = a :=
    (spanFinrank_maximalIdeal_eq_finrank_cotangentSpace A).symm
  have hL1 : b = Module.finrank (ResidueField A) (CotangentSpace A ⧸ W) :=
    spanFinrank_maximalIdeal_eq_finrank_quotient_cotImage f hf
  set s := Module.finrank (ResidueField A) W with hs
  have hsab : s + b = a := by
    rw [hL1, ← hfinV, add_comm]; exact Submodule.finrank_quotient_add_finrank W
  let bW := Module.finBasis (ResidueField A) W
  have hx : ∀ i : Fin s, ∃ m : ↥(maximalIdeal A), (m : A) ∈ I ∧ (maximalIdeal A).toCotangent m =
    (bW i : _) :=
    fun i => exists_eq_toCotangent_of_mem_cotImage (bW i).2
  choose x hxI hxcot using hx
  set J := idealSpan x with hJ
  have hJI : J ≤ I := by
    rw [hJ, idealSpan, Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hxI i
  have hJ𝔪 : J ≤ maximalIdeal A := idealSpan_le x
  have hJtop : J ≠ ⊤ := fun h => (maximalIdeal.isMaximal A).ne_top (top_le_iff.mp (h ▸ hJ𝔪))
  have hWJ : cotImage J = W := by
    refine le_antisymm (cotImage_mono hJI) ?_
    intro w hw
    have hmem : (⟨w, hw⟩ : W) ∈ Submodule.span (ResidueField A) (Set.range bW) := by
      rw [bW.span_eq]; trivial
    have hmap : Submodule.map W.subtype (Submodule.span (ResidueField A) (Set.range bW)) ≤ cotImage
      J := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [Submodule.subtype_apply, ← hxcot i]
      exact toCotangent_mem_cotImage _ (Ideal.subset_span ⟨i, rfl⟩)
    exact hmap (Submodule.mem_map_of_mem hmem)
  have : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJtop
  have : IsLocalRing (A ⧸ J) := IsLocalRing.of_surjective' (Ideal.Quotient.mk J)
    Ideal.Quotient.mk_surjective
  have hμJ : (maximalIdeal (A ⧸ J)).spanFinrank = b := by
    rw [spanFinrank_maximalIdeal_eq_finrank_quotient_cotImage (Ideal.Quotient.mk J)
      Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, hWJ, ← hL1]
  have hμJle : J.spanFinrank ≤ s := by
    rw [hJ, idealSpan]; exact spanFinrank_span_range_le _
  have hjacJ : J ≤ Ring.jacobson A := by rw [ringJacobson_eq_maximalIdeal]; exact hJ𝔪
  have hKrullJ := ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank J hjacJ
  have hhJle : (maximalIdeal (A ⧸ J)).height ≤ b := by
    have := Ideal.height_le_spanFinrank (maximalIdeal (A ⧸ J)) (maximalIdeal.isMaximal _).ne_top
    rw [hμJ] at this; exact this
  have hhJ : (maximalIdeal (A ⧸ J)).height = b := by
    have h1 : ((a : ℕ∞) : WithBot ℕ∞) ≤ ((maximalIdeal (A ⧸ J)).height : WithBot ℕ∞) + (s : ℕ∞) :=
      by
      have := hKrullJ
      rw [hdimA, ← maximalIdeal_height_eq_ringKrullDim] at this
      refine this.trans ?_
      exact add_le_add (le_refl _) (by exact_mod_cast hμJle)
    have h1' : (a : ℕ∞) ≤ (maximalIdeal (A ⧸ J)).height + s := by exact_mod_cast h1
    generalize hh : (maximalIdeal (A ⧸ J)).height = h at h1' hhJle ⊢
    induction h using ENat.recTopCoe with
    | top => exact (ENat.natCast_ne_top b (top_le_iff.mp hhJle)).elim
    | coe m => norm_cast at h1' hhJle ⊢; omega
  have hdimJ : ringKrullDim (A ⧸ J) = b := (ringKrullDim_eq_natCast_iff b).mpr hhJ
  have : IsRegularLocalRing (A ⧸ J) :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (by rw [hμJ, hdimJ])
  have : IsDomain (A ⧸ J) := IsRegularLocalRing.isDomain _
  let gbar : A ⧸ J →+* B := Ideal.Quotient.lift J f (fun y hy => hJI hy)
  have hgbar_mk : ∀ y : A, gbar (Ideal.Quotient.mk J y) = f y := fun y => Ideal.Quotient.lift_mk _
    _ _
  have hgbar : Function.Surjective gbar := by
    intro y; obtain ⟨z, rfl⟩ := hf y; exact ⟨Ideal.Quotient.mk J z, hgbar_mk z⟩
  have hK : RingHom.ker gbar = ⊥ := by
    by_contra hne
    obtain ⟨y, hyK, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hyreg : IsSMulRegular (A ⧸ J) y := IsSMulRegular.of_ne_zero hy0
    have hy𝔪 : y ∈ maximalIdeal (A ⧸ J) := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have := hu.map gbar
      rw [RingHom.mem_ker] at hyK
      rw [hyK] at this
      exact not_isUnit_zero this
    have hdrop := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hyreg hy𝔪
    have hyle : Ideal.span {y} ≤ RingHom.ker gbar :=
      by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hyK
    let g2 : (A ⧸ J) ⧸ Ideal.span {y} →+* B := Ideal.Quotient.lift _ gbar (fun z hz => hyle hz)
    have hg2 : Function.Surjective g2 := by
      intro w; obtain ⟨z, rfl⟩ := hgbar w; exact ⟨Ideal.Quotient.mk _ z, Ideal.Quotient.lift_mk _ _
        _⟩
    have hle := ringKrullDim_le_of_surjective g2 hg2
    rw [hdimB] at hle
    have hytop : Ideal.span {y} ≠ ⊤ := fun h => (maximalIdeal.isMaximal _).ne_top
      (top_le_iff.mp (h ▸ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hy𝔪))))
    have : Nontrivial ((A ⧸ J) ⧸ Ideal.span {y}) := Ideal.Quotient.nontrivial_iff.mpr hytop
    have : IsLocalRing ((A ⧸ J) ⧸ Ideal.span {y}) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    rw [hdimJ, ← maximalIdeal_height_eq_ringKrullDim] at hdrop
    rw [← maximalIdeal_height_eq_ringKrullDim] at hle
    have hle' : (b : ℕ∞) ≤ (maximalIdeal ((A ⧸ J) ⧸ Ideal.span {y})).height := by exact_mod_cast hle
    have hdrop' : (maximalIdeal ((A ⧸ J) ⧸ Ideal.span {y})).height + 1 = b :=
      by exact_mod_cast hdrop
    generalize hh : (maximalIdeal ((A ⧸ J) ⧸ Ideal.span {y})).height = h at hle' hdrop'
    induction h using ENat.recTopCoe with
    | top => exact ENat.top_ne_natCast b (by simpa only [top_add] using hdrop')
    | coe m => norm_cast at hle' hdrop'; omega
  have hIJ : I ≤ J := by
    intro i hi
    have : Ideal.Quotient.mk J i ∈ RingHom.ker gbar := by
      rw [RingHom.mem_ker, hgbar_mk]; exact hi
    rw [hK, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  have hIeqJ : I = J := le_antisymm hIJ hJI
  have hμIle : I.spanFinrank ≤ s := hIeqJ ▸ hμJle
  have hjacI : I ≤ Ring.jacobson A := by rw [ringJacobson_eq_maximalIdeal, hIeqJ]; exact hJ𝔪
  have hKrullI := ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank I hjacI
  have hdimAI : ringKrullDim (A ⧸ I) = b := by
    rw [← hdimB]; exact RingEquiv.ringKrullDim (RingHom.quotientKerEquivOfSurjective hf)
  have hμIge : a ≤ b + I.spanFinrank := by
    rw [hdimA, hdimAI] at hKrullI
    have : ((a : ℕ∞) : WithBot ℕ∞) ≤ ((b : ℕ∞) : WithBot ℕ∞) + (I.spanFinrank : ℕ∞) := hKrullI
    exact_mod_cast this
  have hμI : I.spanFinrank = a - b := by omega
  rw [hdimA, hdimB, hμI]
  have : a - b + b = a := by omega
  exact_mod_cast congrArg (fun n : ℕ => ((n : ℕ∞) : WithBot ℕ∞)) this

end Main

end RSMU

end

end IsRegularLocalRing_spanFinrank_ker_add_ringKrullDim_eq
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.IsRegularLocalRing_spanFinrank_ker_add_ringKrullDim_eq
open IsLocalRing
theorem IsRegularLocalRing.spanFinrank_ker_add_ringKrullDim_eq
    {A B : Type*} [CommRing A] [CommRing B] [IsRegularLocalRing A] [IsRegularLocalRing B]
    (f : A →+* B) (hf : Function.Surjective f) :
    ((RingHom.ker f).spanFinrank : WithBot ℕ∞) + ringKrullDim B = ringKrullDim A :=
  RSMU.main f hf
end
end ProofImplementation

end Src_DotTwoNeronPort072

section Src_DotTwoNeronPort134

open TensorProduct in
noncomputable def FlatDescentGlobal.trans (R₀ E E' B₀ : Type*) [CommRing R₀] [CommRing E]
    [CommRing E'] [CommRing B₀] [Algebra R₀ E] [Algebra R₀ E'] [Algebra R₀ B₀] [Algebra E E']
    [IsScalarTower R₀ E E'] : E ⊗[R₀] B₀ →ₐ[R₀] E' ⊗[R₀] B₀ :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ E E') (AlgHom.id R₀ B₀)

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs
namespace Module_Flat_exists_fg_subalgebra_flat_tensorProduct

open TensorProduct

noncomputable section
namespace FlatDescentGlobal

section BCL

variable {R₀ E E' B₀ : Type*} [CommRing R₀] [CommRing E] [CommRing E'] [CommRing B₀]
  [Algebra R₀ E] [Algebra R₀ E'] [Algebra R₀ B₀] [Algebra E E'] [IsScalarTower R₀ E E']


@[local simp] lemma trans_tmul (e : E) (b : B₀) :
    FlatDescentGlobal.trans R₀ E E' B₀ (e ⊗ₜ b) = algebraMap E E' e ⊗ₜ b := by
  simp [FlatDescentGlobal.trans]

lemma trans_algebraMap (e : E) :
    FlatDescentGlobal.trans R₀ E E' B₀ (algebraMap E (E ⊗[R₀] B₀) e) =
      algebraMap E' (E' ⊗[R₀] B₀) (algebraMap E E' e) := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply]
  simp [FlatDescentGlobal.trans]

theorem flat_atPrime_baseChange (Q' : Ideal (E' ⊗[R₀] B₀)) [Q'.IsPrime]
    (hflat : Module.Flat E (Localization.AtPrime (Q'.comap (FlatDescentGlobal.trans R₀ E E' B₀).toRingHom))) :
    Module.Flat E' (Localization.AtPrime Q') := by
  set π : E ⊗[R₀] B₀ →ₐ[R₀] E' ⊗[R₀] B₀ := FlatDescentGlobal.trans R₀ E E' B₀ with hπ
  set Q : Ideal (E ⊗[R₀] B₀) := Q'.comap π.toRingHom with hQdef
  have hQ : Q.IsPrime := Ideal.comap_isPrime _ _
  let algCC' : Algebra (E ⊗[R₀] B₀) (E' ⊗[R₀] B₀) := π.toRingHom.toAlgebra
  have halgCC' : algebraMap (E ⊗[R₀] B₀) (E' ⊗[R₀] B₀) = π.toRingHom := rfl
  have : IsScalarTower E (E ⊗[R₀] B₀) (E' ⊗[R₀] B₀) :=
    IsScalarTower.of_algebraMap_eq (R := E) (S := E ⊗[R₀] B₀) (A := E' ⊗[R₀] B₀) fun e => by
      rw [halgCC', AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hπ, trans_algebraMap,
        ← IsScalarTower.algebraMap_apply]
  have : IsScalarTower R₀ (E ⊗[R₀] B₀) (E' ⊗[R₀] B₀) :=
    IsScalarTower.of_algebraMap_eq (R := R₀) (S := E ⊗[R₀] B₀) (A := E' ⊗[R₀] B₀) fun r => by
      rw [halgCC', AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  have H1 : Algebra.IsPushout E E' (E ⊗[R₀] B₀) (E' ⊗[R₀] B₀) :=
    Algebra.IsPushout.tensorProduct_tensorProduct R₀ B₀ E E' (by
      ext b
      simp [halgCC', hπ, FlatDescentGlobal.trans])
  have : Algebra.IsPushout E (E ⊗[R₀] B₀) E' (E' ⊗[R₀] B₀) := H1.symm
  set S : Submonoid (E ⊗[R₀] B₀) := Q.primeCompl with hS
  set T : Submonoid (E' ⊗[R₀] B₀) := Algebra.algebraMapSubmonoid (E' ⊗[R₀] B₀) S with hT
  let algCqD : Algebra (Localization.AtPrime Q) (Localization T) :=
    (IsLocalization.map (M := S) (T := T) (Localization T)
      (algebraMap (E ⊗[R₀] B₀) (E' ⊗[R₀] B₀)) (Submonoid.le_comap_map S)).toAlgebra
  have halgCqD : algebraMap (Localization.AtPrime Q) (Localization T) =
      IsLocalization.map (M := S) (T := T) (Localization T)
        (algebraMap (E ⊗[R₀] B₀) (E' ⊗[R₀] B₀)) (Submonoid.le_comap_map S) := rfl
  have : IsScalarTower (E ⊗[R₀] B₀) (Localization.AtPrime Q) (Localization T) :=
    IsScalarTower.of_algebraMap_eq (R := E ⊗[R₀] B₀) (S := Localization.AtPrime Q)
      (A := Localization T) fun c => by
      rw [halgCqD,
        IsScalarTower.algebraMap_apply (E ⊗[R₀] B₀) (E' ⊗[R₀] B₀) (Localization T)]
      exact (IsLocalization.map_eq _ c).symm
  have H2 : Algebra.IsPushout (E ⊗[R₀] B₀) (E' ⊗[R₀] B₀) (Localization.AtPrime Q)
      (Localization T) :=
    Algebra.isPushout_of_isLocalization S (Localization.AtPrime Q) (E' ⊗[R₀] B₀) (Localization T)
  have : IsScalarTower E E' (Localization T) :=
    IsScalarTower.of_algebraMap_eq (R := E) (S := E') (A := Localization T) fun e => by
      rw [IsScalarTower.algebraMap_apply E (E' ⊗[R₀] B₀) (Localization T),
        IsScalarTower.algebraMap_apply E' (E' ⊗[R₀] B₀) (Localization T),
        ← IsScalarTower.algebraMap_apply E E']
  have : IsScalarTower E (Localization.AtPrime Q) (Localization T) :=
    IsScalarTower.of_algebraMap_eq (R := E) (S := Localization.AtPrime Q) (A := Localization T)
      fun e => by
      rw [IsScalarTower.algebraMap_apply E (E ⊗[R₀] B₀) (Localization.AtPrime Q),
        ← IsScalarTower.algebraMap_apply (E ⊗[R₀] B₀) (Localization.AtPrime Q) (Localization T),
        IsScalarTower.algebraMap_apply E (E ⊗[R₀] B₀) (Localization T)]
  have : IsScalarTower E (E' ⊗[R₀] B₀) (Localization T) :=
    IsScalarTower.of_algebraMap_eq (R := E) (S := E' ⊗[R₀] B₀) (A := Localization T) fun e => rfl
  have H3 : Algebra.IsPushout E (Localization.AtPrime Q) E' (Localization T) :=
    (Algebra.IsPushout.comp_iff (R := E) (S := E ⊗[R₀] B₀) (R' := E') (S' := E' ⊗[R₀] B₀)
      (T := Localization.AtPrime Q) (T' := Localization T)).mpr H2.symm
  have hD : Module.Flat E' (Localization T) := by
    have : Algebra.IsPushout E E' (Localization.AtPrime Q) (Localization T) := H3.symm
    have : Module.Flat E' (E' ⊗[E] Localization.AtPrime Q) := inferInstance
    exact Module.Flat.of_linearEquiv
      (Algebra.IsPushout.equiv E E' (Localization.AtPrime Q) (Localization T)).symm.toLinearEquiv
  have hle : T ≤ Q'.primeCompl := by
    rintro x ⟨s, hs, rfl⟩
    intro hx
    exact hs (show s ∈ Q from hx)
  let algDL : Algebra (Localization T) (Localization.AtPrime Q') :=
    IsLocalization.localizationAlgebraOfSubmonoidLe (Localization T) (Localization.AtPrime Q') T
      Q'.primeCompl hle
  have : IsScalarTower (E' ⊗[R₀] B₀) (Localization T) (Localization.AtPrime Q') :=
    IsLocalization.localization_isScalarTower_of_submonoid_le (Localization T)
      (Localization.AtPrime Q') T Q'.primeCompl hle
  have hloc := IsLocalization.isLocalization_of_submonoid_le (Localization T)
    (Localization.AtPrime Q') T Q'.primeCompl hle
  have hDL : Module.Flat (Localization T) (Localization.AtPrime Q') :=
    @IsLocalization.flat (Localization T) (Localization.AtPrime Q') _ _ _ _ hloc
  have : IsScalarTower E' (Localization T) (Localization.AtPrime Q') :=
    IsScalarTower.of_algebraMap_eq (R := E') (S := Localization T) (A := Localization.AtPrime Q')
      fun e => by
      rw [IsScalarTower.algebraMap_apply E' (E' ⊗[R₀] B₀) (Localization.AtPrime Q'),
        IsScalarTower.algebraMap_apply (E' ⊗[R₀] B₀) (Localization T) (Localization.AtPrime Q'),
        ← IsScalarTower.algebraMap_apply E' (E' ⊗[R₀] B₀) (Localization T)]
  have := hD
  have := hDL
  exact Module.Flat.trans E' (Localization T) (Localization.AtPrime Q')

end BCL

section Levels

variable {R₀ R B₀ : Type*} [CommRing R₀] [CommRing R] [CommRing B₀] [Algebra R₀ R] [Algebra R₀ B₀]

noncomputable abbrev lv (E : Subalgebra R₀ R) : ↥E ⊗[R₀] B₀ →ₐ[R₀] R ⊗[R₀] B₀ :=
  Algebra.TensorProduct.map E.val (AlgHom.id R₀ B₀)

noncomputable abbrev tr {E E' : Subalgebra R₀ R} (h : E ≤ E') : ↥E ⊗[R₀] B₀ →ₐ[R₀] ↥E' ⊗[R₀] B₀ :=
  Algebra.TensorProduct.map (Subalgebra.inclusion h) (AlgHom.id R₀ B₀)

lemma lv_comp_tr {E E' : Subalgebra R₀ R} (h : E ≤ E') :
    (lv (B₀ := B₀) E').comp (tr h) = lv E := by
  rw [lv, tr, ← Algebra.TensorProduct.map_comp]
  rfl

lemma lv_tr {E E' : Subalgebra R₀ R} (h : E ≤ E') (x : ↥E ⊗[R₀] B₀) :
    lv E' (tr h x) = lv E x := by
  rw [← AlgHom.comp_apply, lv_comp_tr]

lemma tr_comp_tr {E E' E'' : Subalgebra R₀ R} (h : E ≤ E') (h' : E' ≤ E'') :
    (tr (B₀ := B₀) h').comp (tr h) = tr (h.trans h') := by
  rw [tr, tr, ← Algebra.TensorProduct.map_comp]
  rfl

lemma tr_tr {E E' E'' : Subalgebra R₀ R} (h : E ≤ E') (h' : E' ≤ E'') (x : ↥E ⊗[R₀] B₀) :
    tr h' (tr h x) = tr (h.trans h') x := by
  rw [← AlgHom.comp_apply, tr_comp_tr]

lemma tr_refl (E : Subalgebra R₀ R) (x : ↥E ⊗[R₀] B₀) : tr (le_refl E) x = x := by
  have : tr (B₀ := B₀) (le_refl E) = AlgHom.id R₀ _ := by
    rw [tr, ← Algebra.TensorProduct.map_id]
    rfl
  rw [this]; rfl

def U (E : Subalgebra R₀ R) : Set (PrimeSpectrum (↥E ⊗[R₀] B₀)) :=
  {Q | Module.Flat E (Localization.AtPrime Q.asIdeal)}

def V (E : Subalgebra R₀ R) : Set (PrimeSpectrum (R ⊗[R₀] B₀)) :=
  PrimeSpectrum.comap (lv (B₀ := B₀) E).toRingHom ⁻¹' U E

set_option synthInstance.maxHeartbeats 120000 in
theorem U_mono {E E' : Subalgebra R₀ R} (h : E ≤ E') (Q' : PrimeSpectrum (↥E' ⊗[R₀] B₀))
    (hQ : PrimeSpectrum.comap (tr h).toRingHom Q' ∈ U (B₀ := B₀) E) : Q' ∈ U E' := by
  let : Algebra E E' := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower R₀ E E' := IsScalarTower.of_algebraMap_eq (R := R₀) (S := E) (A := E')
    fun r => Subtype.ext rfl
  have htr : FlatDescentGlobal.trans R₀ E E' B₀ = tr h := by
    have : IsScalarTower.toAlgHom R₀ (↥E) (↥E') = Subalgebra.inclusion h := AlgHom.ext fun _ => rfl
    rw [FlatDescentGlobal.trans, this]
  simp only [U, Set.mem_ofPred_eq, PrimeSpectrum.comap_asIdeal] at hQ ⊢
  have hQ' : Module.Flat E
      (Localization.AtPrime (Q'.asIdeal.comap (FlatDescentGlobal.trans R₀ E E' B₀).toRingHom)) := by
    rw [htr]; exact hQ
  exact flat_atPrime_baseChange Q'.asIdeal hQ'

lemma comap_lv_eq {E E' : Subalgebra R₀ R} (h : E ≤ E') (P : PrimeSpectrum (R ⊗[R₀] B₀)) :
    PrimeSpectrum.comap (tr (B₀ := B₀) h).toRingHom (PrimeSpectrum.comap (lv E').toRingHom P) =
      PrimeSpectrum.comap (lv E).toRingHom P := by
  have h1 : (lv (B₀ := B₀) E).toRingHom = (lv E').toRingHom.comp (tr h).toRingHom := by
    rw [← lv_comp_tr h]; rfl
  rw [h1, PrimeSpectrum.comap_comp]
  rfl

theorem V_mono {E E' : Subalgebra R₀ R} (h : E ≤ E') : V (B₀ := B₀) E ⊆ V E' := by
  intro P hP
  simp only [V, Set.mem_preimage] at hP ⊢
  refine U_mono h _ ?_
  rw [comap_lv_eq]
  exact hP

theorem exists_fg_mem_range_lv (b : R ⊗[R₀] B₀) :
    ∃ E : Subalgebra R₀ R, E.FG ∧ b ∈ Set.range (lv (B₀ := B₀) E) := by
  induction b using TensorProduct.inductionOn with
  | tmul r b =>
    refine ⟨Algebra.adjoin R₀ {r}, ⟨{r}, by rw [Finset.coe_singleton]⟩, ?_⟩
    refine ⟨⟨r, Algebra.subset_adjoin (Set.mem_singleton r)⟩ ⊗ₜ b, ?_⟩
    simp [lv]
  | add x y hx hy =>
    obtain ⟨E, hE, x', hx'⟩ := hx
    obtain ⟨E', hE', y', hy'⟩ := hy
    refine ⟨E ⊔ E', hE.sup hE',
      tr (le_sup_left : E ≤ E ⊔ E') x' + tr (le_sup_right : E' ≤ E ⊔ E') y', ?_⟩
    rw [map_add, lv_tr, lv_tr, hx', hy']

lemma lv_eq_rTensor (E : Subalgebra R₀ R) (x : ↥E ⊗[R₀] B₀) :
    lv E x = LinearMap.rTensor B₀ E.val.toLinearMap x := by
  induction x using TensorProduct.inductionOn with
  | tmul e b => simp [lv]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

lemma tr_eq_rTensor {E E' : Subalgebra R₀ R} (h : E ≤ E') (x : ↥E ⊗[R₀] B₀) :
    tr h x = LinearMap.rTensor B₀ (Subalgebra.inclusion h).toLinearMap x := by
  induction x using TensorProduct.inductionOn with
  | tmul e b => simp [tr]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem exists_fg_tr_eq_zero {E : Subalgebra R₀ R} (hE : E.FG) (x : ↥E ⊗[R₀] B₀)
    (hx : lv E x = 0) : ∃ E' : Subalgebra R₀ R, ∃ h : E ≤ E', E'.FG ∧ tr h x = 0 := by
  classical
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset x
  set N : Submodule R₀ R :=
    Submodule.span R₀ ((fun i => (i.1 : R)) '' (S : Set (↥E × B₀))) with hNdef
  have hNfg : N.FG := Submodule.fg_span ((S.finite_toSet).image _)
  have hNE : ∀ n ∈ N, n ∈ E := by
    intro n hn
    have : N ≤ Subalgebra.toSubmodule E := by
      rw [hNdef, Submodule.span_le]
      rintro _ ⟨i, _, rfl⟩
      exact i.1.2
    exact this hn
  let ι : N →ₗ[R₀] ↥E :=
    { toFun := fun n => ⟨n.1, hNE n.1 n.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hmemN : ∀ i ∈ S, (i.1 : R) ∈ N := fun i hi =>
    Submodule.subset_span ⟨i, hi, rfl⟩
  let xN : N ⊗[R₀] B₀ := ∑ i ∈ S.attach, (⟨(i.1.1 : R), hmemN i.1 i.2⟩ : N) ⊗ₜ i.1.2
  have hxN : LinearMap.rTensor B₀ ι xN = x := by
    simp only [xN, map_sum, LinearMap.rTensor_tmul]
    conv_rhs => rw [hS, ← Finset.sum_attach]
    rfl
  have hval : N.subtype = E.val.toLinearMap ∘ₗ ι := by ext; rfl
  have h0 : LinearMap.rTensor B₀ N.subtype xN = LinearMap.rTensor B₀ N.subtype 0 := by
    rw [map_zero, hval, LinearMap.rTensor_comp, LinearMap.comp_apply, hxN, ← lv_eq_rTensor, hx]
  obtain ⟨N', hN'fg, hNN', hzero⟩ := Submodule.FG.exists_rTensor_fg_inclusion_eq (M := B₀) hNfg h0
  rw [map_zero] at hzero
  obtain ⟨t, ht⟩ := hN'fg
  refine ⟨E ⊔ Algebra.adjoin R₀ (t : Set R), le_sup_left, hE.sup ⟨t, rfl⟩, ?_⟩
  have hN'E : ∀ n ∈ N', n ∈ E ⊔ Algebra.adjoin R₀ (t : Set R) := by
    intro n hn
    rw [← ht] at hn
    exact (le_sup_right : Algebra.adjoin R₀ (t : Set R) ≤ E ⊔ Algebra.adjoin R₀ (t : Set R))
      (Algebra.span_le_adjoin R₀ _ hn)
  let ι' : N' →ₗ[R₀] ↥(E ⊔ Algebra.adjoin R₀ (t : Set R)) :=
    { toFun := fun n => ⟨n.1, hN'E n.1 n.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcomp : (Subalgebra.inclusion (le_sup_left :
      E ≤ E ⊔ Algebra.adjoin R₀ (t : Set R))).toLinearMap ∘ₗ ι =
      ι' ∘ₗ Submodule.inclusion hNN' := by ext; rfl
  rw [tr_eq_rTensor, ← hxN, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp,
    LinearMap.rTensor_comp, LinearMap.comp_apply, hzero, map_zero]

end Levels

section Noetherian

variable {R₀ R B₀ : Type*} [CommRing R₀] [CommRing R] [CommRing B₀] [Algebra R₀ R] [Algebra R₀ B₀]

theorem isOpen_V [IsNoetherianRing R₀] [Algebra.FiniteType R₀ B₀] {E : Subalgebra R₀ R}
    (hE : E.FG) : IsOpen (V (B₀ := B₀) E) := by
  have : IsNoetherianRing E := isNoetherianRing_of_fg hE
  have : Algebra.FiniteType (↥E) (↥E ⊗[R₀] B₀) := inferInstance
  have hU : IsOpen (U (B₀ := B₀) E) := Module.Flat.isOpen_setOf_flat_localization_atPrime
  exact hU.preimage (PrimeSpectrum.continuous_comap _)

theorem exists_fg_mem_V [IsNoetherianRing R₀] [Algebra.FiniteType R₀ B₀]
    [Module.Flat R (R ⊗[R₀] B₀)] (P : PrimeSpectrum (R ⊗[R₀] B₀)) :
    ∃ E : Subalgebra R₀ R, E.FG ∧ P ∈ V (B₀ := B₀) E := by
  have : Module.Flat (R ⊗[R₀] B₀) (Localization.AtPrime P.asIdeal) :=
    IsLocalization.flat _ P.asIdeal.primeCompl
  have : Module.Flat R (Localization.AtPrime P.asIdeal) :=
    Module.Flat.trans R (R ⊗[R₀] B₀) (Localization.AtPrime P.asIdeal)
  obtain ⟨R₁, hR₁, hflat⟩ :=
    Module.Flat.exists_fg_subalgebra_flat_localization_tensorProduct (R₀ := R₀) (R := R)
      (B₀ := B₀) P.asIdeal
  refine ⟨R₁, hR₁, ?_⟩
  simp only [V, U, Set.mem_preimage, Set.mem_ofPred_eq, PrimeSpectrum.comap_asIdeal]
  exact hflat

theorem exists_fg_V_eq_univ [IsNoetherianRing R₀] [Algebra.FiniteType R₀ B₀]
    [Module.Flat R (R ⊗[R₀] B₀)] (s : Finset R) :
    ∃ E : Subalgebra R₀ R, E.FG ∧ (↑s : Set R) ⊆ E ∧ V (B₀ := B₀) E = Set.univ := by
  classical
  let ι := {E : Subalgebra R₀ R // E.FG}
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i : ι => V (B₀ := B₀) i.1)
    (fun i => isOpen_V i.2) (fun P _ => by
      obtain ⟨E, hE, hP⟩ := exists_fg_mem_V (R₀ := R₀) (B₀ := B₀) P
      exact Set.mem_iUnion.mpr ⟨⟨E, hE⟩, hP⟩)
  refine ⟨t.sup (fun i => i.1) ⊔ Algebra.adjoin R₀ (s : Set R), ?_, ?_, ?_⟩
  · refine Subalgebra.FG.sup ?_ ⟨s, rfl⟩
    refine Finset.sup_induction Subalgebra.fg_bot (fun a ha b hb => ha.sup hb) (fun i _ => i.2)
  · exact fun x hx => (le_sup_right : Algebra.adjoin R₀ (s : Set R) ≤ _) (Algebra.subset_adjoin hx)
  · refine Set.eq_univ_of_forall fun P => ?_
    obtain ⟨i, hi, hP⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ P))
    have hle : i.1 ≤ t.sup (fun i => i.1) ⊔ Algebra.adjoin R₀ (s : Set R) :=
      le_sup_of_le_left (Finset.le_sup (f := fun i : ι => i.1) hi)
    exact V_mono hle hP

theorem noetherian_case [IsNoetherianRing R₀] [Algebra.FiniteType R₀ B₀]
    [Module.Flat R (R ⊗[R₀] B₀)] (s : Finset R) :
    ∃ R₁ : Subalgebra R₀ R, R₁.FG ∧ (↑s : Set R) ⊆ R₁ ∧ Module.Flat R₁ (R₁ ⊗[R₀] B₀) := by
  classical
  obtain ⟨E₁, hE₁, hs, hV⟩ := exists_fg_V_eq_univ (R₀ := R₀) (B₀ := B₀) (R := R) s
  have hclosed : IsClosed (U (B₀ := B₀) E₁)ᶜ := by
    have : IsNoetherianRing E₁ := isNoetherianRing_of_fg hE₁
    exact (Module.Flat.isOpen_setOf_flat_localization_atPrime).isClosed_compl
  obtain ⟨𝔞, h𝔞⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hclosed
  have htop : 𝔞.map (lv (B₀ := B₀) E₁) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    let P : PrimeSpectrum (R ⊗[R₀] B₀) := ⟨M, hM.isPrime⟩
    have hP : P ∈ V (B₀ := B₀) E₁ := by rw [hV]; exact Set.mem_univ _
    have hmem : PrimeSpectrum.comap (lv (B₀ := B₀) E₁).toRingHom P ∈ (U (B₀ := B₀) E₁)ᶜ := by
      rw [h𝔞, PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.comap_asIdeal]
      exact (Ideal.map_le_iff_le_comap.mp hle : _)
    exact hmem hP
  have h1 : (1 : R ⊗[R₀] B₀) ∈ Submodule.span (R ⊗[R₀] B₀) ((lv (B₀ := B₀) E₁) '' 𝔞) := by
    have : (𝔞.map (lv (B₀ := B₀) E₁) : Ideal (R ⊗[R₀] B₀)) =
        Submodule.span (R ⊗[R₀] B₀) ((lv (B₀ := B₀) E₁) '' 𝔞) := rfl
    rw [← this, htop]; trivial
  obtain ⟨n, c, a, hsum⟩ := Submodule.mem_span_set'.mp h1
  have hlift : ∀ i : Fin n, ∃ E : Subalgebra R₀ R, E.FG ∧ c i ∈ Set.range (lv (B₀ := B₀) E) :=
    fun i => exists_fg_mem_range_lv (c i)
  choose F hF hcF using hlift
  let E₂ : Subalgebra R₀ R := E₁ ⊔ Finset.univ.sup F
  have h12 : E₁ ≤ E₂ := le_sup_left
  have hE₂ : E₂.FG := hE₁.sup
    (Finset.sup_induction Subalgebra.fg_bot (fun a ha b hb => ha.sup hb) (fun i _ => hF i))
  have hFle : ∀ i, F i ≤ E₂ := fun i =>
    le_sup_of_le_right (Finset.le_sup (f := F) (Finset.mem_univ i))
  choose c' hc' using hcF
  have ha : ∀ i, ∃ a' ∈ 𝔞, lv (B₀ := B₀) E₁ a' = (a i : R ⊗[R₀] B₀) := fun i => by
    obtain ⟨a', ha', h⟩ := (a i).2
    exact ⟨a', ha', h⟩
  choose a' ha' hla' using ha
  let w : ↥E₂ ⊗[R₀] B₀ := ∑ i, tr (hFle i) (c' i) * tr h12 (a' i)
  have hw𝔞 : w ∈ 𝔞.map (tr (B₀ := B₀) h12) := by
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (ha' i))
  have hw1 : lv E₂ w = 1 := by
    simp only [w, map_sum, map_mul, lv_tr, hla', hc']
    rw [← hsum]
    simp [smul_eq_mul]
  obtain ⟨E₃, h23, hE₃, hker⟩ :=
    exists_fg_tr_eq_zero hE₂ (w - 1) (by rw [map_sub, hw1, map_one, sub_self])
  refine ⟨E₃, hE₃, hs.trans (h12.trans h23 : E₁ ≤ E₃), ?_⟩
  have h13 : E₁ ≤ E₃ := h12.trans h23
  have htop₃ : 𝔞.map (tr (B₀ := B₀) h13) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have : tr h23 w = 1 := by
      rw [map_sub, map_one, sub_eq_zero] at hker; exact hker
    rw [← this]
    have hle : (𝔞.map (tr (B₀ := B₀) h12)).map (tr h23) ≤ 𝔞.map (tr h13) := by
      refine Ideal.map_le_iff_le_comap.mpr (Ideal.map_le_iff_le_comap.mpr fun x hx => ?_)
      simp only [Ideal.mem_comap, tr_tr]
      exact Ideal.mem_map_of_mem _ hx
    exact hle (Ideal.mem_map_of_mem _ hw𝔞)
  have hall : ∀ Q : PrimeSpectrum (↥E₃ ⊗[R₀] B₀), Q ∈ U (B₀ := B₀) E₃ := by
    intro Q
    refine U_mono h13 Q ?_
    by_contra hQ
    have hQ' : PrimeSpectrum.comap (tr (B₀ := B₀) h13).toRingHom Q ∈ (U (B₀ := B₀) E₁)ᶜ := hQ
    rw [h𝔞, PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.comap_asIdeal] at hQ'
    have : 𝔞.map (tr (B₀ := B₀) h13) ≤ Q.asIdeal := Ideal.map_le_iff_le_comap.mpr hQ'
    rw [htop₃] at this
    exact Q.2.ne_top (top_le_iff.mp this)
  exact Module.flat_of_isLocalized_maximal (↥E₃ ⊗[R₀] B₀) (↥E₃ ⊗[R₀] B₀)
    (fun P _ => Localization.AtPrime P) (fun P _ => Algebra.linearMap _ _)
    (fun P hP => hall ⟨P, hP.isPrime⟩)

end Noetherian

section General

variable {R₀ R B₀ : Type*} [CommRing R₀] [CommRing R] [CommRing B₀] [Algebra R₀ R] [Algebra R₀ B₀]

theorem flat_iff_of_model {A₀ B₀₀ : Type*} [CommRing A₀] [CommRing B₀₀] [Algebra A₀ R₀]
    [Algebra A₀ B₀₀] (e₀ : R₀ ⊗[A₀] B₀₀ ≃ₐ[R₀] B₀)
    (T : Type*) [CommRing T] [Algebra R₀ T] [Algebra A₀ T] [IsScalarTower A₀ R₀ T] :
    Module.Flat T (T ⊗[R₀] B₀) ↔ Module.Flat T (T ⊗[A₀] B₀₀) := by
  let e : T ⊗[A₀] B₀₀ ≃ₗ[T] T ⊗[R₀] B₀ :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A₀ R₀ T T B₀₀).symm ≪≫ₗ
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T T) e₀.toLinearEquiv
  exact ⟨fun _ => Module.Flat.of_linearEquiv e, fun _ => Module.Flat.of_linearEquiv e.symm⟩

theorem general_case [Algebra.FinitePresentation R₀ B₀] [Module.Flat R (R ⊗[R₀] B₀)]
    (s : Finset R) :
    ∃ R₁ : Subalgebra R₀ R, R₁.FG ∧ (↑s : Set R) ⊆ R₁ ∧ Module.Flat R₁ (R₁ ⊗[R₀] B₀) := by
  classical
  let P := Algebra.Presentation.ofFinitePresentation R₀ B₀
  let A₀ := P.Core
  have : Algebra.FiniteType ℤ A₀ := inferInstance
  have : IsNoetherianRing A₀ := Algebra.FiniteType.isNoetherianRing ℤ A₀
  let B₀₀ := P.ModelOfHasCoeffs A₀
  have : Algebra.FinitePresentation A₀ B₀₀ := inferInstance
  have : Algebra.FiniteType A₀ B₀₀ := inferInstance
  let e₀ : R₀ ⊗[A₀] B₀₀ ≃ₐ[R₀] B₀ := P.tensorModelOfHasCoeffsEquiv A₀
  let : Algebra A₀ R := ((algebraMap R₀ R).comp (algebraMap A₀ R₀)).toAlgebra
  have : IsScalarTower A₀ R₀ R :=
    IsScalarTower.of_algebraMap_eq (R := A₀) (S := R₀) (A := R) fun _ => rfl
  have : Module.Flat R (R ⊗[A₀] B₀₀) := (flat_iff_of_model e₀ R).mp inferInstance
  obtain ⟨R₁', hfg', hs', hflat'⟩ := noetherian_case (R₀ := A₀) (R := R) (B₀ := B₀₀) s
  obtain ⟨t, ht⟩ := hfg'
  refine ⟨Algebra.adjoin R₀ (t : Set R), ⟨t, rfl⟩, ?_, ?_⟩
  · have hle : R₁' ≤ (Algebra.adjoin R₀ (t : Set R)).restrictScalars A₀ := by
      rw [← ht]
      exact Algebra.adjoin_le Algebra.subset_adjoin
    exact hs'.trans hle
  · set R₁ : Subalgebra R₀ R := Algebra.adjoin R₀ (t : Set R) with hR₁
    have hle : ∀ x ∈ R₁', x ∈ R₁ := by
      have : R₁' ≤ R₁.restrictScalars A₀ := by
        rw [← ht]
        exact Algebra.adjoin_le Algebra.subset_adjoin
      exact fun x hx => this hx
    let : Algebra A₀ R₁ := ((algebraMap R₀ R₁).comp (algebraMap A₀ R₀)).toAlgebra
    have : IsScalarTower A₀ R₀ R₁ :=
      IsScalarTower.of_algebraMap_eq (R := A₀) (S := R₀) (A := R₁) fun _ => rfl
    let j : R₁' →ₐ[A₀] R₁ :=
      { toFun := fun x => ⟨x.1, hle x.1 x.2⟩
        map_one' := rfl
        map_zero' := rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    let : Algebra R₁' R₁ := j.toRingHom.toAlgebra
    have : IsScalarTower A₀ R₁' R₁ :=
      IsScalarTower.of_algebraMap_eq (R := A₀) (S := R₁') (A := R₁) fun a => (j.commutes a).symm
    have : Module.Flat R₁ (R₁ ⊗[R₁'] (R₁' ⊗[A₀] B₀₀)) := inferInstance
    have : Module.Flat R₁ (R₁ ⊗[A₀] B₀₀) :=
      Module.Flat.of_linearEquiv
        (TensorProduct.AlgebraTensorModule.cancelBaseChange A₀ R₁' R₁ R₁ B₀₀).symm
    exact (flat_iff_of_model e₀ R₁).mpr inferInstance

end General

end FlatDescentGlobal


end


end Module_Flat_exists_fg_subalgebra_flat_tensorProduct
end AlgebraicCurves.Foundations.Algebra.Proofs
end ProofImplementation

noncomputable section
namespace AlgebraicCurves.Foundations.Algebra.Proofs.Module_Flat_exists_fg_subalgebra_flat_tensorProduct
open TensorProduct
theorem s4root_Module_Flat_exists_fg_subalgebra_flat_tensorProduct
    {R₀ R B₀ : Type*} [CommRing R₀] [CommRing R] [CommRing B₀]
    [Algebra R₀ R] [Algebra R₀ B₀] [Algebra.FinitePresentation R₀ B₀]
    [Module.Flat R (R ⊗[R₀] B₀)] (s : Finset R) :
    ∃ R₁ : Subalgebra R₀ R, R₁.FG ∧ (↑s : Set R) ⊆ R₁ ∧ Module.Flat R₁ (R₁ ⊗[R₀] B₀) :=
  FlatDescentGlobal.general_case s

end AlgebraicCurves.Foundations.Algebra.Proofs.Module_Flat_exists_fg_subalgebra_flat_tensorProduct

alias Module.Flat.exists_fg_subalgebra_flat_tensorProduct := AlgebraicCurves.Foundations.Algebra.Proofs.Module_Flat_exists_fg_subalgebra_flat_tensorProduct.s4root_Module_Flat_exists_fg_subalgebra_flat_tensorProduct

end

end Src_DotTwoNeronPort134

section Src_DotTwoStacksTorsionCharpoly

public noncomputable section

open Polynomial

namespace Stacks.TorsionCount

variable {H : Type*} [AddCommGroup H] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

abbrev tors (H : Type*) [AddCommGroup H] (n : ℕ) : AddSubgroup H :=
  (Submodule.torsionBy ℤ H (n : ℤ)).toAddSubgroup

theorem mem_tors {n : ℕ} {x : H} : x ∈ tors H n ↔ n • x = 0 := by
  rw [AddSubgroup.mem_mk, Submodule.mem_toAddSubmonoid, Submodule.mem_torsionBy_iff, natCast_zsmul]

theorem exists_natCard_tors_eq_pow [Finite H] (k : ℕ) :
    ∃ a : ℕ, Nat.card (tors H (ℓ ^ k)) = ℓ ^ a := by
  have hpos : Nat.card (tors H (ℓ ^ k)) ≠ 0 := Nat.card_pos.ne'
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hpos fun {d} hd hdvd => ?_⟩
  have : Fact d.Prime := ⟨hd⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' d hdvd
  have h1 : (ℓ ^ k) • x = 0 := Subtype.ext (mem_tors.1 x.property)
  have h2 : d ∣ ℓ ^ k := hx ▸ addOrderOf_dvd_of_nsmul_eq_zero h1
  exact (Nat.prime_dvd_prime_iff_eq hd hℓ.out).1 (hd.dvd_of_dvd_pow h2)

omit hℓ in

theorem tors_pow_mono {a b : ℕ} (hab : a ≤ b) : tors H (ℓ ^ a) ≤ tors H (ℓ ^ b) := fun x hx => by
  rw [mem_tors] at hx ⊢
  rw [← Nat.pow_sub_mul_pow ℓ hab, mul_comm, mul_nsmul, hx, nsmul_zero]

theorem natCard_tors_mul_natCard_tors_of_coprime [Finite H] {a b : ℕ} (hab : a.Coprime b)
    (h : a * b = Nat.card H) : Nat.card (tors H a) * Nat.card (tors H b) = Nat.card H := by
  rw [← Nat.card_prod]
  refine Nat.card_eq_of_bijective (fun y => (y.1 : H) + y.2) ⟨fun y z hyz => ?_, fun x => ?_⟩
  · have hd : (y.1 : H) - z.1 = z.2 - y.2 := by
      simp only at hyz
      rw [sub_eq_sub_iff_add_eq_add, hyz, add_comm]
    have h1 : a • ((y.1 : H) - z.1) = 0 := by
      rw [nsmul_sub, mem_tors.1 y.1.property, mem_tors.1 z.1.property, sub_zero]
    have h2 : b • ((y.1 : H) - z.1) = 0 := by
      rw [hd, nsmul_sub, mem_tors.1 y.2.property, mem_tors.1 z.2.property, sub_zero]
    have h0 : (y.1 : H) - z.1 = 0 := AddMonoid.addOrderOf_eq_one_iff.1 <|
      Nat.Coprime.eq_one_of_dvd (Nat.Coprime.of_dvd (addOrderOf_dvd_of_nsmul_eq_zero h1)
        (addOrderOf_dvd_of_nsmul_eq_zero h2) hab) dvd_rfl
    have h0' : (z.2 : H) - y.2 = 0 := hd ▸ h0
    exact Prod.ext (Subtype.ext (sub_eq_zero.1 h0)) (Subtype.ext (sub_eq_zero.1 h0').symm)
  · obtain ⟨α, β, hαβ⟩ : ∃ α β : ℤ, α * a + β * b = 1 := by
      refine ⟨Nat.gcdA a b, Nat.gcdB a b, ?_⟩
      have := Nat.gcd_eq_gcd_ab a b
      rw [hab.gcd_eq_one, Nat.cast_one] at this
      linarith
    have hnx : Nat.card H • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.1 (addOrderOf_dvd_natCard x)
    refine ⟨(⟨(β * b) • x, mem_tors.2 ?_⟩, ⟨(α * a) • x, mem_tors.2 ?_⟩), ?_⟩
    · rw [← natCast_zsmul, smul_smul, show (a : ℤ) * (β * b) = β * Nat.card H by
        rw [← h]; push_cast; ring, mul_zsmul, natCast_zsmul, hnx, zsmul_zero]
    · rw [← natCast_zsmul, smul_smul, show (b : ℤ) * (α * a) = α * Nat.card H by
        rw [← h]; push_cast; ring, mul_zsmul, natCast_zsmul, hnx, zsmul_zero]
    · simp only
      rw [← add_zsmul, add_comm, hαβ, one_zsmul]

theorem natCard_tors_pow_eq [Finite H] (N : ℕ) (hN : (Nat.card H).factorization ℓ ≤ N) :
    Nat.card (tors H (ℓ ^ N)) = ℓ ^ (Nat.card H).factorization ℓ := by
  set n := Nat.card H
  set v := n.factorization ℓ
  set m := n / ℓ ^ v
  have hn0 : n ≠ 0 := Nat.card_pos.ne'
  have hnm : ℓ ^ v * m = n := Nat.ordProj_mul_ordCompl_eq_self n ℓ
  have hm : ¬ ℓ ∣ m := Nat.not_dvd_ordCompl hℓ.out hn0
  have hcop : Nat.Coprime (ℓ ^ v) m := Nat.Coprime.pow_left _ ((hℓ.out.coprime_iff_not_dvd).2 hm)

  have hTN : tors H (ℓ ^ N) = tors H (ℓ ^ v) := by
    refine le_antisymm (fun x hx => ?_) (tors_pow_mono hN)
    rw [mem_tors] at hx ⊢
    have h2 : addOrderOf x ∣ ℓ ^ v * m := hnm ▸ addOrderOf_dvd_natCard x
    exact addOrderOf_dvd_iff_nsmul_eq_zero.1 ((Nat.Coprime.coprime_dvd_left
      (addOrderOf_dvd_of_nsmul_eq_zero hx) (Nat.Coprime.pow_left _
        ((hℓ.out.coprime_iff_not_dvd).2 hm))).dvd_of_dvd_mul_right h2)
  rw [hTN]

  obtain ⟨a, ha⟩ := exists_natCard_tors_eq_pow (H := H) (ℓ := ℓ) v
  have hsum : Nat.card (tors H (ℓ ^ v)) * Nat.card (tors H m) = n :=
    natCard_tors_mul_natCard_tors_of_coprime hcop hnm
  have hTm : ¬ ℓ ∣ Nat.card (tors H m) := fun hd => by
    obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card' ℓ hd
    have : m • (y : H) = 0 := mem_tors.1 y.property
    have hy' : addOrderOf (y : H) = ℓ := by rw [AddSubgroup.addOrderOf_coe, hy]
    exact hm (hy' ▸ addOrderOf_dvd_of_nsmul_eq_zero this)
  rw [ha] at hsum ⊢
  have hv : (ℓ ^ a * Nat.card (tors H m)).factorization ℓ = a := by
    rw [Nat.factorization_mul (pow_ne_zero _ hℓ.out.ne_zero) Nat.card_pos.ne',
      Finsupp.add_apply, hℓ.out.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hTm, add_zero]
  rw [← hv, hsum]

theorem factorization_le_of_natCard_tors_lt [Finite H] (N : ℕ)
    (h : Nat.card (tors H (ℓ ^ N)) < ℓ ^ N) : (Nat.card H).factorization ℓ ≤ N := by
  by_contra hvN
  push Not at hvN
  set v := (Nat.card H).factorization ℓ
  have hstab : ∀ k j, tors H (ℓ ^ (k + 1)) = tors H (ℓ ^ k) →
      tors H (ℓ ^ (k + j)) = tors H (ℓ ^ k) := by
    intro k j hk
    induction j with
    | zero => rfl
    | succ j ih =>
      refine le_antisymm (fun x hx => ?_) (ih ▸ tors_pow_mono (by omega))
      rw [← ih, mem_tors]
      have : (ℓ ^ j) • x ∈ tors H (ℓ ^ (k + 1)) := by
        rw [mem_tors, smul_smul, ← pow_add, show k + 1 + j = k + (j + 1) by ring]
        exact mem_tors.1 hx
      rw [hk, mem_tors, smul_smul, ← pow_add] at this
      exact this
  have hv := natCard_tors_pow_eq (H := H) (ℓ := ℓ) v le_rfl
  have main : ∀ k, k ≤ N → ℓ ^ k ≤ Nat.card (tors H (ℓ ^ k)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      by_cases heq : tors H (ℓ ^ (k + 1)) = tors H (ℓ ^ k)
      · exfalso
        have h1 := hstab k (v - k) heq
        have h2 := hstab k (N - k) heq
        rw [show k + (v - k) = v by omega] at h1
        rw [show k + (N - k) = N by omega] at h2
        rw [h2, ← h1, hv] at h
        exact absurd h (not_lt.2 (Nat.pow_le_pow_right hℓ.out.pos hvN.le))
      · obtain ⟨a, ha⟩ := exists_natCard_tors_eq_pow (H := H) (ℓ := ℓ) k
        obtain ⟨b, hb⟩ := exists_natCard_tors_eq_pow (H := H) (ℓ := ℓ) (k + 1)
        have hdvd := AddSubgroup.card_dvd_of_le (tors_pow_mono (H := H) (ℓ := ℓ) (Nat.le_succ k))
        rw [ha, hb] at hdvd
        have hab : a ≤ b := (Nat.pow_dvd_pow_iff_le_right hℓ.out.one_lt).1 hdvd
        have hne : a ≠ b := fun e => heq (AddSubgroup.eq_of_le_of_card_ge
          (tors_pow_mono (Nat.le_succ k)) (by rw [ha, hb, e])).symm
        rw [hb, pow_succ]
        calc ℓ ^ k * ℓ ≤ ℓ ^ a * ℓ := Nat.mul_le_mul_right _ (ha ▸ ih)
          _ = ℓ ^ (a + 1) := (pow_succ _ _).symm
          _ ≤ ℓ ^ b := Nat.pow_le_pow_right hℓ.out.pos (by omega)
  exact absurd (main N le_rfl) (not_le.2 h)

theorem index_range_mulVecLin {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) (hB : B.det ≠ 0) :
    (LinearMap.range B.mulVecLin).toAddSubgroup.index = B.det.natAbs := by
  classical
  have hli := Matrix.linearIndependent_cols_of_det_ne_zero hB
  have hspan : Submodule.span ℤ (Set.range B.col) = LinearMap.range B.mulVecLin :=
    (Matrix.range_mulVecLin B).symm
  let bN : Module.Basis (Fin r) ℤ (LinearMap.range B.mulVecLin) :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)
  rw [AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin r)) _ bN, Module.Basis.det_apply]
  congr 2
  ext i j
  simp only [bN, Module.Basis.toMatrix_apply, Pi.basisFun_repr, Module.Basis.map_apply,
    LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]
  rfl

private theorem finiteIndex_range_mulVecLin {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ)
    (hB : B.det ≠ 0) : (LinearMap.range B.mulVecLin).toAddSubgroup.FiniteIndex :=
  ⟨by rw [index_range_mulVecLin B hB]; exact Int.natAbs_ne_zero.2 hB⟩

private theorem natCard_quotient_range_mulVecLin {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ)
    (hB : B.det ≠ 0) :
    Nat.card ((Fin r → ℤ) ⧸ (LinearMap.range B.mulVecLin).toAddSubgroup) = B.det.natAbs := by
  have := finiteIndex_range_mulVecLin B hB
  rw [← AddSubgroup.index_eq_card, index_range_mulVecLin B hB]

def mulVecMod {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) (N : ℕ) :
    (Fin r → ZMod (ℓ ^ N)) →+ (Fin r → ZMod (ℓ ^ N)) :=
  (B.map (Int.castRingHom (ZMod (ℓ ^ N)))).mulVecLin.toAddMonoidHom

def nsmulHom (G : Type*) [AddCommGroup G] (n : ℕ) : G →+ G where
  toFun x := n • x
  map_zero' := nsmul_zero n
  map_add' x y := nsmul_add x y n

omit hℓ in

private theorem comap_range_mulVecMod_eq {r N : ℕ} (B : Matrix (Fin r) (Fin r) ℤ)
    (π : (Fin r → ℤ) →+ (Fin r → ZMod (ℓ ^ N))) (hπapp : ∀ x i, π x i = (x i : ZMod (ℓ ^ N)))
    (hπ : Function.Surjective π) (hπB : ∀ x, π (B.mulVec x) = mulVecMod (ℓ := ℓ) B N (π x)) :
    AddSubgroup.comap π (mulVecMod (ℓ := ℓ) B N).range =
      AddSubgroup.comap (QuotientAddGroup.mk' (LinearMap.range B.mulVecLin).toAddSubgroup)
        (nsmulHom ((Fin r → ℤ) ⧸ (LinearMap.range B.mulVecLin).toAddSubgroup) (ℓ ^ N)).range := by
  set L := (LinearMap.range B.mulVecLin).toAddSubgroup
  set q : (Fin r → ℤ) →+ (Fin r → ℤ) ⧸ L := QuotientAddGroup.mk' L
  ext x
  simp only [AddSubgroup.mem_comap, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨y', rfl⟩ := hπ y
    rw [← hπB] at hy
    have h0 : π (x - B.mulVec y') = 0 := by rw [map_sub, hy, sub_self]
    have hdiv : ∀ i, ((ℓ ^ N : ℕ) : ℤ) ∣ (x - B.mulVec y') i := fun i => by
      have := congrFun h0 i
      rw [hπapp, Pi.zero_apply] at this
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
    choose z hz using hdiv
    refine ⟨q z, ?_⟩
    have : x = B.mulVec y' + (ℓ ^ N : ℕ) • z := by
      funext i
      rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      have := hz i
      simp only [Pi.sub_apply] at this
      push_cast at this ⊢
      linarith
    rw [this, map_add]
    have hBq : q (B.mulVec y') = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨y', rfl⟩
    rw [hBq, zero_add, map_nsmul]
    rfl
  · rintro ⟨g, hg⟩
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective L g
    have : q (x - (ℓ ^ N : ℕ) • z) = 0 := by
      rw [map_sub, map_nsmul, ← hg]
      exact sub_self _
    obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff _).1 this
    refine ⟨π y, ?_⟩
    rw [← hπB]
    change π (B.mulVecLin y) = π x
    rw [hy, map_sub, map_nsmul]
    have hz0 : (ℓ ^ N : ℕ) • π z = 0 := by
      funext i
      rw [Pi.smul_apply, hπapp, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [hz0, sub_zero]

theorem natCard_ker_mulVecMod {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) (hB : B.det ≠ 0) (N : ℕ) :
    Nat.card (mulVecMod (ℓ := ℓ) B N).ker = Nat.card (tors ((Fin r → ℤ) ⧸
      (LinearMap.range B.mulVecLin).toAddSubgroup) (ℓ ^ N)) := by
  classical
  have : NeZero (ℓ ^ N) := ⟨pow_ne_zero _ hℓ.out.ne_zero⟩
  set L := (LinearMap.range B.mulVecLin).toAddSubgroup
  have := finiteIndex_range_mulVecLin B hB
  set G := (Fin r → ℤ) ⧸ L
  set q : (Fin r → ℤ) →+ G := QuotientAddGroup.mk' L
  let π : (Fin r → ℤ) →+ (Fin r → ZMod (ℓ ^ N)) :=
    { toFun := fun x i => (x i : ZMod (ℓ ^ N))
      map_zero' := by funext; simp
      map_add' := fun _ _ => by funext; simp }
  have hπapp : ∀ x i, π x i = (x i : ZMod (ℓ ^ N)) := fun _ _ => rfl
  have hπ : Function.Surjective π := fun y => ⟨fun i => ((y i).val : ℤ), funext fun i => by
    rw [hπapp]
    simp⟩
  have hπB : ∀ x, π (B.mulVec x) = mulVecMod (ℓ := ℓ) B N (π x) := fun x => by
    funext i
    simp only [hπapp, mulVecMod, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Matrix.map_apply,
      Int.coe_castRingHom]
  have hker_tors : (nsmulHom G (ℓ ^ N)).ker = tors G (ℓ ^ N) := by
    ext x
    rw [AddMonoidHom.mem_ker, mem_tors]
    rfl
  have hcomap : AddSubgroup.comap π (mulVecMod (ℓ := ℓ) B N).range =
      AddSubgroup.comap q (nsmulHom G (ℓ ^ N)).range :=
    comap_range_mulVecMod_eq B π hπapp hπ hπB
  have : Finite G := AddSubgroup.finite_quotient_of_finiteIndex
  rw [← AddSubgroup.index_range, ← AddSubgroup.index_comap_of_surjective _ hπ, hcomap,
    AddSubgroup.index_comap_of_surjective _ (QuotientAddGroup.mk'_surjective L),
    AddSubgroup.index_range, hker_tors]

theorem exists_mulVec_eq_zero_not_dvd {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) (hB : B.det = 0) :
    ∃ w : Fin r → ℤ, B.mulVec w = 0 ∧ ∃ i, ¬ (ℓ : ℤ) ∣ w i := by
  classical
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hB
  have hex : ∃ n, ∃ v : Fin r → ℤ, v ≠ 0 ∧ B.mulVec v = 0 ∧ ∑ i, (v i).natAbs = n :=
    ⟨_, v, hv0, hv, rfl⟩
  obtain ⟨w, hw0, hw, hwn⟩ := Nat.find_spec hex
  refine ⟨w, hw, ?_⟩
  by_contra hall
  push Not at hall
  choose u hu using hall
  have hu0 : u ≠ 0 := fun h => hw0 (funext fun i => by rw [hu i, h, Pi.zero_apply, mul_zero])
  have hwu : w = (ℓ : ℤ) • u := funext hu
  have hℓ0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.out.ne_zero
  have hBu : B.mulVec u = 0 := by
    rw [hwu, Matrix.mulVec_smul] at hw
    exact (smul_eq_zero.1 hw).resolve_left hℓ0
  have hlt : ∑ i, (u i).natAbs < Nat.find hex := by
    rw [← hwn]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hu0
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
    · rw [hu i, Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 hℓ0)
    · rw [hu j, Int.natAbs_mul]
      exact lt_mul_left (Int.natAbs_pos.2 hj) (by simpa using hℓ.out.one_lt)
  exact Nat.find_min hex hlt ⟨u, hu0, hBu, rfl⟩

theorem natCard_ker_mulVecMod_of_lt {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) (N : ℕ)
    (h : Nat.card (mulVecMod (ℓ := ℓ) B N).ker < ℓ ^ N) :
    B.det ≠ 0 ∧ B.det.natAbs.factorization ℓ ≤ N ∧
      Nat.card (mulVecMod (ℓ := ℓ) B N).ker = ℓ ^ B.det.natAbs.factorization ℓ := by
  classical
  have : NeZero (ℓ ^ N) := ⟨pow_ne_zero _ hℓ.out.ne_zero⟩
  have hdet : B.det ≠ 0 := by
    intro hB
    obtain ⟨w, hw, i, hi⟩ := exists_mulVec_eq_zero_not_dvd (ℓ := ℓ) B hB
    let w' : Fin r → ZMod (ℓ ^ N) := fun i => (w i : ZMod (ℓ ^ N))
    have hw' : w' ∈ (mulVecMod (ℓ := ℓ) B N).ker := by
      rw [AddMonoidHom.mem_ker]
      funext j
      have := congrArg (fun v : Fin r → ℤ => (v j : ZMod (ℓ ^ N))) hw
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Pi.zero_apply,
        Int.cast_zero] at this
      simpa [mulVecMod, Matrix.mulVec, dotProduct, w'] using this
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have h1 : (1 : ℕ) ≤ Nat.card (mulVecMod (ℓ := ℓ) B 0).ker := Nat.card_pos
      have h2 : ℓ ^ 0 = 1 := pow_zero ℓ
      omega
    have hord : addOrderOf w' = ℓ ^ N := by
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      refine addOrderOf_eq_prime_pow (fun h0 => hi ?_) (funext fun j => ?_)
      · have := congrFun h0 i
        simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, w'] at this
        have h2 : ((ℓ ^ (N' + 1) : ℕ) : ℤ) ∣ (ℓ ^ N' : ℕ) * w i := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast at this ⊢
          exact this
        push_cast at h2
        rw [pow_succ] at h2
        exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hℓ.out.ne_zero))).1 h2
      · simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, w']
        rw [show ((ℓ ^ (N' + 1) : ℕ) : ZMod (ℓ ^ (N' + 1))) = 0 from ZMod.natCast_self _, zero_mul]
    have := addOrderOf_dvd_natCard (⟨w', hw'⟩ : (mulVecMod (ℓ := ℓ) B N).ker)
    rw [AddSubgroup.addOrderOf_mk, hord] at this
    exact absurd (Nat.le_of_dvd Nat.card_pos this) (not_le.2 h)
  have := finiteIndex_range_mulVecLin B hdet
  have : Finite ((Fin r → ℤ) ⧸ (LinearMap.range B.mulVecLin).toAddSubgroup) :=
    AddSubgroup.finite_quotient_of_finiteIndex
  have hcard := natCard_quotient_range_mulVecLin B hdet
  rw [natCard_ker_mulVecMod B hdet] at h ⊢
  have hv := factorization_le_of_natCard_tors_lt N h
  rw [hcard] at hv
  refine ⟨hdet, hv, ?_⟩
  rw [natCard_tors_pow_eq N (by rwa [hcard]), hcard]

theorem natCard_ker_mulVecMod_of_le {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) (hdet : B.det ≠ 0)
    (N : ℕ) (hN : B.det.natAbs.factorization ℓ ≤ N) :
    Nat.card (mulVecMod (ℓ := ℓ) B N).ker = ℓ ^ B.det.natAbs.factorization ℓ := by
  have := finiteIndex_range_mulVecLin B hdet
  have : Finite ((Fin r → ℤ) ⧸ (LinearMap.range B.mulVecLin).toAddSubgroup) :=
    AddSubgroup.finite_quotient_of_finiteIndex
  have hcard := natCard_quotient_range_mulVecLin B hdet
  rw [natCard_ker_mulVecMod B hdet, natCard_tors_pow_eq N (by rwa [hcard]), hcard]

end Stacks.TorsionCount

namespace Stacks.Polynomial

theorem det_aeval_eq_resultant_charpoly_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    {r : ℕ} (M : Matrix (Fin r) (Fin r) K) (R : K[X]) :
    (aeval M R).det = M.charpoly.resultant R r R.natDegree := by
  classical
  have hroots : Multiset.card R.roots = R.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hR := C_leadingCoeff_mul_prod_multiset_X_sub_C hroots
  have hc : M.charpoly.natDegree = r := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [resultant_comm, resultant_eq_prod_eval R M.charpoly r hc.le (IsAlgClosed.splits R)]
  have hdet : ∀ μ : K, (aeval M (X - C μ)).det = (-1) ^ r * M.charpoly.eval μ := fun μ => by
    rw [Matrix.eval_charpoly, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      show M - μ • (1 : Matrix (Fin r) (Fin r) K) = -(Matrix.scalar (Fin r) μ - M) by
        rw [neg_sub, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal],
      Matrix.det_neg, Fintype.card_fin]
  let Φ : K[X] →* K := Matrix.detMonoidHom.comp (aeval M).toRingHom.toMonoidHom
  have hΦ : ∀ S, Φ S = (aeval M S).det := fun _ => rfl
  rw [← hΦ]
  conv_lhs => rw [← hR]
  rw [map_mul, map_multiset_prod, Multiset.map_map, hΦ, aeval_C, Algebra.algebraMap_eq_smul_one,
    Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  simp only [Function.comp_def, hΦ, hdet, Multiset.prod_map_mul, Multiset.map_const',
    Multiset.prod_replicate, hroots]
  ring

theorem mapMatrix_aeval {A B : Type*} [CommRing A] [CommRing B] {r : ℕ} (f : A →+* B)
    (M : Matrix (Fin r) (Fin r) A) (R : A[X]) :
    f.mapMatrix (aeval M R) = aeval (f.mapMatrix M) (R.map f) := by
  rw [aeval_def, aeval_def, hom_eval₂, eval₂_map]
  congr 1
  ext a i j
  simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
  split_ifs <;> simp

private theorem det_aeval_eq_resultant_charpoly_of_injective {A K : Type*} [CommRing A] [Field K]
    [IsAlgClosed K] (ι : A →+* K) (hι : Function.Injective ι) {r : ℕ}
    (M : Matrix (Fin r) (Fin r) A) (R : A[X]) :
    (aeval M R).det = M.charpoly.resultant R r R.natDegree := by
  apply hι
  rw [RingHom.map_det, mapMatrix_aeval, ← resultant_map_map, RingHom.mapMatrix_apply,
    ← Matrix.charpoly_map, det_aeval_eq_resultant_charpoly_of_isAlgClosed,
    natDegree_map_eq_of_injective hι]

theorem det_aeval_eq_resultant_charpoly_int {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) (R : ℤ[X]) :
    (aeval B R).det = B.charpoly.resultant R r R.natDegree :=
  det_aeval_eq_resultant_charpoly_of_injective (Int.castRingHom (AlgebraicClosure ℚ))
    (RingHom.injective_int _) B R

theorem det_aeval_eq_resultant_charpoly {K : Type*} [Field K] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) K) (R : K[X]) :
    (aeval M R).det = M.charpoly.resultant R r R.natDegree :=
  det_aeval_eq_resultant_charpoly_of_injective (algebraMap K (AlgebraicClosure K))
    (algebraMap K (AlgebraicClosure K)).injective M R

theorem normForm_eq_resultant {χ : ℚ[X]} (hχ : χ.Monic) (R : ℤ[X]) :
    normForm χ R = χ.resultant (R.map (Int.castRingHom ℚ)) := by
  classical
  set pb := AdjoinRoot.powerBasis' hχ
  have hchar : (Algebra.leftMulMatrix pb.basis (AdjoinRoot.root χ)).charpoly = χ := by
    have h := charpoly_leftMulMatrix pb
    rwa [AdjoinRoot.powerBasis'_gen, AdjoinRoot.minpoly_root hχ.ne_zero, hχ.leadingCoeff, inv_one,
      C_1, mul_one] at h
  have hdim : pb.dim = χ.natDegree := AdjoinRoot.powerBasis'_dim hχ
  rw [normForm, Algebra.norm_eq_matrix_det pb.basis, ← AdjoinRoot.aeval_eq, ← aeval_algHom_apply,
    det_aeval_eq_resultant_charpoly, hchar, hdim]

end Stacks.Polynomial

namespace Stacks.TorsionCount

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

def scaleEmb {n N : ℕ} (h : n ≤ N) : ZMod (ℓ ^ n) →+ ZMod (ℓ ^ N) :=
  ZMod.lift (ℓ ^ n) ⟨(AddMonoidHom.mulLeft ((ℓ : ZMod (ℓ ^ N)) ^ (N - n))).comp
    (Int.castAddHom (ZMod (ℓ ^ N))), by
      change (ℓ : ZMod (ℓ ^ N)) ^ (N - n) * (((ℓ ^ n : ℕ) : ℤ) : ZMod (ℓ ^ N)) = 0
      rw [Int.cast_natCast, Nat.cast_pow, ← pow_add, Nat.sub_add_cancel h]
      exact_mod_cast ZMod.natCast_self (ℓ ^ N)⟩

omit hℓ in

theorem scaleEmb_intCast {n N : ℕ} (h : n ≤ N) (k : ℤ) :
    scaleEmb (ℓ := ℓ) h (k : ZMod (ℓ ^ n)) = (ℓ : ZMod (ℓ ^ N)) ^ (N - n) * k := by
  rw [scaleEmb, ZMod.lift_coe]
  rfl

omit hℓ in

theorem scaleEmb_mul {n N : ℕ} (h : n ≤ N) (c : ZMod (ℓ ^ N)) (a : ZMod (ℓ ^ n)) :
    scaleEmb (ℓ := ℓ) h (ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ ^ n)) c * a) =
      c * scaleEmb h a := by
  obtain ⟨c, rfl⟩ := ZMod.intCast_surjective c
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
  rw [map_intCast, ← Int.cast_mul, scaleEmb_intCast, scaleEmb_intCast]
  push_cast
  ring

theorem scaleEmb_injective {n N : ℕ} (h : n ≤ N) : Function.Injective (scaleEmb (ℓ := ℓ) h) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
  rw [scaleEmb_intCast] at ha
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have : ((ℓ ^ N : ℕ) : ℤ) ∣ (ℓ : ℤ) ^ (N - n) * a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact ha
  rw [show ((ℓ ^ N : ℕ) : ℤ) = (ℓ : ℤ) ^ (N - n) * (ℓ : ℤ) ^ n by
    push_cast; rw [← pow_add, Nat.sub_add_cancel h]] at this
  push_cast
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hℓ.out.ne_zero))).1 this

theorem mem_range_scaleEmb {n N : ℕ} (h : n ≤ N) (b : ZMod (ℓ ^ N)) (hb : (ℓ ^ n) • b = 0) :
    ∃ a, scaleEmb (ℓ := ℓ) h a = b := by
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
  have hdvd : ((ℓ ^ N : ℕ) : ℤ) ∣ (ℓ : ℤ) ^ n * b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [nsmul_eq_mul] at hb
    push_cast at hb ⊢
    exact hb
  rw [show ((ℓ ^ N : ℕ) : ℤ) = (ℓ : ℤ) ^ n * (ℓ : ℤ) ^ (N - n) by
    push_cast; rw [← pow_add, Nat.add_sub_cancel' h]] at hdvd
  obtain ⟨t, ht⟩ := (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hℓ.out.ne_zero))).1
    hdvd
  exact ⟨(t : ZMod (ℓ ^ n)), by rw [scaleEmb_intCast, ht]; push_cast; ring⟩

def compatibleSubring (ℓ : ℕ) : Subring (∀ N : ℕ, ZMod (ℓ ^ N)) where
  carrier := {x | ∀ n N (h : n ≤ N), ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ ^ n)) (x N) = x n}; add_mem' {x y} hx hy n N h := by simp only [Pi.add_apply, map_add, hx n N h, hy n N h]
  mul_mem' {x y} hx hy n N h := by simp only [Pi.mul_apply, map_mul, hx n N h, hy n N h]
  one_mem' n N h := by simp only [Pi.one_apply, map_one]
  zero_mem' n N h := by simp only [Pi.zero_apply, map_zero]
  neg_mem' {x} hx n N h := by simp only [Pi.neg_apply, map_neg, hx n N h]

theorem exists_toZModPow_eq (x : ∀ N : ℕ, ZMod (ℓ ^ N))
    (hx : ∀ n N (h : n ≤ N), ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ ^ n)) (x N) = x n) :
    ∃ y : ℤ_[ℓ], ∀ N, PadicInt.toZModPow N y = x N := by
  let f : ∀ k, compatibleSubring ℓ →+* ZMod (ℓ ^ k) := fun k =>
    (Pi.evalRingHom (fun N => ZMod (ℓ ^ N)) k).comp (compatibleSubring ℓ).subtype
  have hf : ∀ (k1 k2 : ℕ) (hk : k1 ≤ k2),
      (ZMod.castHom (pow_dvd_pow ℓ hk) (ZMod (ℓ ^ k1))).comp (f k2) = f k1 :=
    fun k1 k2 hk => RingHom.ext fun z => z.property k1 k2 hk
  refine ⟨PadicInt.lift hf ⟨x, hx⟩, fun N => ?_⟩
  exact congrArg (fun φ => φ ⟨x, hx⟩) (PadicInt.lift_spec hf N)

theorem exists_map_toZModPow_eq (c : ∀ N : ℕ, (ZMod (ℓ ^ N))[X]) (d : ℕ)
    (hd : ∀ N, (c N).natDegree ≤ d)
    (hc : ∀ n N (h : n ≤ N), (c N).map (ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ ^ n))) = c n) :
    ∃ F : ℤ_[ℓ][X], F.natDegree ≤ d ∧ ∀ N, F.map (PadicInt.toZModPow N) = c N := by
  choose y hy using fun k => exists_toZModPow_eq (ℓ := ℓ) (fun N => (c N).coeff k)
    (fun n N h => by rw [← hc n N h, coeff_map])
  refine ⟨∑ k ∈ Finset.range (d + 1), C (y k) * X ^ k, ?_, fun N => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  · ext k
    rw [coeff_map, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_range]
    split_ifs with hk
    · exact hy k N
    · rw [map_zero, coeff_eq_zero_of_natDegree_lt ((hd N).trans_lt (by omega))]

end Stacks.TorsionCount

end

end Src_DotTwoStacksTorsionCharpoly

section Src_DotTwoTamePort029

private local instance s5FPOfFinite {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] [Algebra.FinitePresentation R S] : Module.FinitePresentation R S :=
  Module.FinitePresentation.of_finite_of_finitePresentation (R := R) (S := S)

open TensorProduct

universe u v

section

open Localization in
lemma AlgHom.exists_cover_eq_of_eq {R A B : Type*} [CommRing R] (S : Submonoid R)
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Module.Finite R A]
    (Rₚ : Type*) (Aₚ Bₚ : Type u) [CommRing Rₚ] [CommRing Aₚ] [CommRing Bₚ]
    [Algebra R Rₚ] [Algebra R Aₚ] [Algebra R Bₚ] [Algebra Rₚ Aₚ] [Algebra Rₚ Bₚ]
    [Algebra A Aₚ] [Algebra B Bₚ]
    [IsScalarTower R A Aₚ] [IsScalarTower R B Bₚ] [IsScalarTower R Rₚ Aₚ] [IsScalarTower R Rₚ Bₚ]
    [IsLocalization S Rₚ] [IsLocalization (Algebra.algebraMapSubmonoid A S) Aₚ]
    [IsLocalization (Algebra.algebraMapSubmonoid B S) Bₚ]
    (f g : A →ₐ[R] B) (hf : IsLocalization.mapₐ S Rₚ Aₚ Bₚ f = IsLocalization.mapₐ S Rₚ Aₚ Bₚ g) :
    ∃ (r : S),
      Algebra.TensorProduct.map (.id (Away r.val) (Away r.val)) f =
        Algebra.TensorProduct.map (.id (Away r.val) (Away r.val)) g := by
  let u : B →ₗ[R] Bₚ := (IsScalarTower.toAlgHom R B Bₚ).toLinearMap
  have : IsLocalizedModule S u := by
    simp only [u]
    rw [isLocalizedModule_iff_isLocalization]
    infer_instance
  obtain ⟨s, hs⟩ := by
    refine Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule S
      (N := B) (N' := Bₚ) (M := A) u f g ?_
    ext x
    change algebraMap B Bₚ (f x) = algebraMap B Bₚ (g x)
    simpa using DFunLike.congr_fun hf (algebraMap A Aₚ x)
  use s
  ext a
  simp only [Algebra.TensorProduct.map_restrictScalars_comp_includeRight, coe_comp,
    Function.comp_apply, Algebra.TensorProduct.includeRight_apply]
  have hun : IsUnit ((algebraMap R (Away s.val ⊗[R] B) s)) := by
    rw [IsScalarTower.algebraMap_apply R (Away s.val) _]
    apply (IsLocalization.Away.algebraMap_isUnit s.val).map
  suffices s.val • ((1 : Away s.val) ⊗ₜ[R] f a) = s.val • (1 ⊗ₜ[R] g a) by
    apply hun.mul_left_cancel
    rwa [← Algebra.smul_def, ← Algebra.smul_def]
  have := DFunLike.congr_fun hs a
  simp only [Submonoid.smul_def, LinearMap.smul_apply] at this
  rw [← TensorProduct.tmul_smul]
  rw [← TensorProduct.tmul_smul]
  exact congrArg (fun b : B ↦ (1 : Away s.val) ⊗ₜ[R] b) this

end

section Equalizer

def AlgHom.equalizerCongr {R A A' B B' : Type*} [CommSemiring R]
    [Semiring A] [Semiring A'] [Semiring B] [Semiring B']
    [Algebra R A] [Algebra R A'] [Algebra R B] [Algebra R B']
    (eA : A ≃ₐ[R] A') (eB : B ≃ₐ[R] B')
    {f g : A →ₐ[R] B} {f' g' : A' →ₐ[R] B'}
    (hf : eB.toAlgHom.comp f = f'.comp eA) (hg : eB.toAlgHom.comp g = g'.comp eA) :
    AlgHom.equalizer f g ≃ₐ[R] AlgHom.equalizer f' g' :=
  AlgEquiv.ofAlgHom
    (AlgHom.codRestrict (eA.toAlgHom.comp (equalizer f g).val) _ <| by
      intro x
      simp only [coe_comp, AlgEquiv.coe_toAlgHom, Subalgebra.coe_val, Function.comp_apply,
        mem_equalizer]
      rw [← hf', x.2, hg'])
    (AlgHom.codRestrict (eA.symm.toAlgHom.comp (equalizer f' g').val) _ <| by
      intro x
      simp only [coe_comp, AlgEquiv.coe_toAlgHom, Subalgebra.coe_val, Function.comp_apply,
        mem_equalizer]
      apply eB.injective
      rw [hf', hg', AlgEquiv.apply_symm_apply, x.2])
    (by ext x; exact eA.apply_symm_apply x)
    (by ext x; exact eA.symm_apply_apply x)
   where
    hf' (x) : eB (f x) = f' (eA x) := DFunLike.congr_fun hf x
    hg' (x) : eB (g x) = g' (eA x) := DFunLike.congr_fun hg x

def AlgHom.equalizerCongrOfEq {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] {f g f' g' : A →ₐ[R] B}
    (hf : f = f') (hg : g = g') :
    AlgHom.equalizer f g ≃ₐ[R] AlgHom.equalizer f' g' :=
  AlgHom.equalizerCongr AlgEquiv.refl AlgEquiv.refl
    (by subst hf; ext x; rfl) (by subst hg; ext x; rfl)

end Equalizer

section rankAtStalk

lemma Algebra.exists_cover_rankAtStalk_eq {R : Type*} (S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Module.FinitePresentation R S] [Module.Flat R S] (p : Ideal R) [p.IsPrime] :
    ∃ r ∉ p,
      Module.rankAtStalk (R := Localization.Away r) (Localization.Away r ⊗[R] S) =
        Module.rankAtStalk S ⟨p, inferInstance⟩ := by
  obtain ⟨U, hU, hp, heq⟩ := (Module.isLocallyConstant_rankAtStalk (M := S)).exists_open ⟨p, ‹_›⟩
  obtain ⟨V, ⟨r, rfl⟩, (hr : r ∉ p), hrU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hU
  refine ⟨r, hr, ?_⟩
  ext q
  rw [Module.rankAtStalk_baseChange]
  apply heq
  apply hrU
  simp only [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, Set.mem_compl_iff,
    PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
    SetLike.mem_coe]
  obtain ⟨-, b⟩ := (IsLocalization.isPrime_iff_isPrime_disjoint (.powers r) _ q.asIdeal).mp q.2
  rw [Set.disjoint_left] at b
  simp only [SetLike.mem_coe, Ideal.coe_comap, Set.mem_preimage] at b
  apply b
  exact ⟨1, pow_one r⟩

end rankAtStalk

namespace RingHom

def IsFiniteSplit {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  letI : Algebra R S := f.toAlgebra
  Algebra.IsFiniteSplit R S

end RingHom

section

variable {E F : Type*}

def AlgHom.compRight (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (σ : E → F) :
    (F → S) →ₐ[R] E → S :=
  AlgHom.pi (fun f ↦ Pi.evalAlgHom R _ (σ f))

@[simp]
lemma AlgHom.compRight_apply (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (σ : E → F)
    (x : F → S) (i : E) :
    AlgHom.compRight R S σ x i = x (σ i) :=
  rfl

instance [Finite F] (σ τ : E → F) : Finite (Function.Coequalizer σ τ) :=
  Finite.of_surjective _ (Function.Coequalizer.mk_surjective σ τ)

def RingHom.compRight (R : Type*) [CommRing R] {E F : Type*} (σ : E → F) :
    (F → R) →+* (E → R) :=
  RingHom.pi (fun f ↦ Pi.evalRingHom _ (σ f))

@[simp]
lemma RingHom.compRight_apply (R : Type*) [CommRing R] {E F : Type*} (σ : E → F)
    (x : F → R) (i : E) :
    compRight R σ x i = x (σ i) :=
  rfl

def AlgHom.equalizerCompRightEquiv (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (σ τ : E → F) :
    AlgHom.equalizer (AlgHom.compRight R S σ) (AlgHom.compRight R S τ) ≃ₐ[R]
      Function.Coequalizer σ τ → S :=
  AlgEquiv.ofAlgHom
    (AlgHom.pi (Function.Coequalizer.desc σ τ
      (fun f ↦ (Pi.evalAlgHom R (fun _ ↦ S) f).comp
        (equalizer (AlgHom.compRight R S σ) (AlgHom.compRight R S τ)).val)
        (by ext f ⟨x, hx⟩; exact congrFun hx f)))
    (codRestrict (.compRight _ _ (Function.Coequalizer.mk _ _))
      (equalizer _ _)
      (fun x ↦ by ext e; simp only [AlgHom.compRight_apply]; rw [Function.Coequalizer.condition]))
    (by
      ext f x
      obtain ⟨x, rfl⟩ := Function.Coequalizer.mk_surjective _ _ x
      rfl)
    (by ext f x; rfl)

instance (R : Type*) [CommRing R] [Finite E] [Finite F] (σ τ : E → F) :
    Algebra.IsFiniteSplit R
      (AlgHom.equalizer (AlgHom.compRight R R σ) (AlgHom.compRight R R τ)) :=
  Algebra.IsFiniteSplit.of_algEquiv (AlgHom.equalizerCompRightEquiv R R σ τ).symm

open AlgHom in
private lemma s5_AlgHom_eq_compRight_of_no_nontrivial_isIdempotentElem {R E F : Type*} [Finite E]
    [Nonempty E] [CommRing R] (H : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (f : (E → R) →ₐ[R] F → R) : ∃ (σ : F → E), f = .compRight R R σ := by
  nontriviality R
  cases nonempty_fintype E
  classical
  have hor (i) (j) : f (Pi.single j 1) i = 0 ∨ f (Pi.single j 1) i = 1 := by
    apply H
    unfold IsIdempotentElem
    rw [← Pi.mul_apply, ← map_mul, ← Pi.single_mul_left]
    simp only [Pi.single_eq_same, one_mul]
  have (x : F) : ∃ (y : E), f (Pi.single y 1) x = 1 := by
    by_contra! hc
    replace hc (y : E) : f (Pi.single y 1) x = 0 := by
      obtain (h|h) := hor x y
      · assumption
      · exact (hc y h).elim
    have : 1 = ∑ y : E, f (Pi.single y 1) x := by
      rw [← Fintype.sum_apply]
      rw [← map_sum, Finset.univ_sum_single, ← Pi.one_def, map_one, Pi.one_apply]
    simp_rw [hc] at this
    exact one_ne_zero (by simpa only [Finset.sum_const_zero] using this)
  have (x : F) : ∃! (y : E), f (Pi.single y 1) x = 1 := by
    apply existsUnique_of_exists_of_unique
    · exact this x
    · intro a b ha hb
      by_contra! h
      have : (Pi.single a 1) * (Pi.single b 1 : E → R) = 0 := by
        simp [← Pi.single_mul_left, h]
      apply_fun ((f ·) · x) at this
      simp [ha, hb] at this
  choose σ hσ hun using this
  use σ
  ext x i
  induction x using Pi.single_induction with
  | zero => simp only [map_zero, Pi.zero_apply, AlgHom.compRight_apply]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | single j r =>
      have : Pi.single j r = r • (Pi.single j 1 : E → R) := by
        simpa only [smul_eq_mul, mul_one] using (Pi.single_smul' j r (1 : R))
      rw [this]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, AlgHom.compRight_apply]
      congr
      obtain (h|h) := hor i j
      · have : j ≠ σ i := by
          intro hj
          subst hj
          exact zero_ne_one (h.symm.trans (hσ i))
        exact h.trans
          (Pi.single_eq_of_ne (M := fun _ : E => R) this.symm (1 : R)).symm
      · have := hun i j h
        subst this
        exact (hσ i).trans
          (Pi.single_eq_same (M := fun _ : E => R) (σ i) (1 : R)).symm

alias AlgHom.eq_compRight_of_no_nontrivial_isIdempotentElem := s5_AlgHom_eq_compRight_of_no_nontrivial_isIdempotentElem

open AlgHom in
private lemma s5_AlgHom_eq_compRight_of_no_nontrivial_isIdempotentElem' {R E F : Type*} [Finite E]
    [CommRing R] [Nontrivial R] (H : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (f : (E → R) →ₐ[R] F → R) : ∃ (σ : F → E), f = .compRight R R σ := by
  cases isEmpty_or_nonempty E
  · have : Subsingleton (F → R) := f.codomain_trivial
    cases isEmpty_or_nonempty F
    · use default
      apply Subsingleton.elim
    · simpa using false_of_nontrivial_of_subsingleton (F → R)
  · apply eq_compRight_of_no_nontrivial_isIdempotentElem H

alias AlgHom.eq_compRight_of_no_nontrivial_isIdempotentElem' := s5_AlgHom_eq_compRight_of_no_nontrivial_isIdempotentElem'

lemma IsLocalRing.isIdempotentElem_iff_eq_zero_or_eq_one {R : Type*} [CommRing R] [IsLocalRing R]
    {e : R} : IsIdempotentElem e ↔ e = 0 ∨ e = 1 := by
  refine ⟨fun he ↦ ?_, ?_⟩
  · obtain (h|h) := IsLocalRing.isUnit_or_isUnit_one_sub_self e
    · exact Or.inr ((IsIdempotentElem.iff_eq_one_of_isUnit h).mp he)
    · exact Or.inl
        (sub_eq_self.mp ((IsIdempotentElem.iff_eq_one_of_isUnit h).mp he.one_sub))
  · rintro (h|h) <;> subst h
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one

open RingHom in
private lemma s5_RingHom_eq_compRight_of_isLocalHom {R E F : Type*} [Finite E] [CommRing R]
    (f : (E → R) →ₐ[R] F → R) [IsLocalRing R] :
    ∃ (σ : F → E), f = .compRight R R σ := by
  apply AlgHom.eq_compRight_of_no_nontrivial_isIdempotentElem'
  intro e he
  rwa [IsLocalRing.isIdempotentElem_iff_eq_zero_or_eq_one] at he

alias RingHom.eq_compRight_of_isLocalHom := s5_RingHom_eq_compRight_of_isLocalHom

open AlgHom in
open Localization in
private lemma s5_AlgHom_exists_cover_eq_compRight'' {R : Type*} {E F : Type u} [Finite E] [Finite F]
    [CommRing R]
    (f : (E → R) →ₐ[R] F → R) (p : Ideal R) [p.IsPrime] :
    ∃ r ∉ p, ∃ (σ : F → E),
      Algebra.TensorProduct.map (.id (Away r) (Away r)) f =
        Algebra.TensorProduct.map (.id (Away r) (Away r)) (.compRight _ _ σ) := by
  have : IsLocalization (Algebra.algebraMapSubmonoid (E → R) p.primeCompl)
      (E → Localization.AtPrime p) := by
    rw [← isLocalizedModule_iff_isLocalization]
    convert IsLocalizedModule.pi p.primeCompl (fun _ ↦ Algebra.linearMap R (Localization.AtPrime p))
    all_goals first | rfl | infer_instance
  have : IsLocalization (Algebra.algebraMapSubmonoid (F → R) p.primeCompl)
      (F → Localization.AtPrime p) := by
    rw [← isLocalizedModule_iff_isLocalization]
    convert IsLocalizedModule.pi p.primeCompl (fun _ ↦ Algebra.linearMap R (Localization.AtPrime p))
    all_goals first | rfl | infer_instance
  let fₚ : (E → Localization.AtPrime p) →ₐ[Localization.AtPrime p] F → Localization.AtPrime p :=
    IsLocalization.mapₐ p.primeCompl (Localization.AtPrime p)
      (E → Localization.AtPrime p)
      (F → Localization.AtPrime p) f
  obtain ⟨σ, hσ⟩ := RingHom.eq_compRight_of_isLocalHom fₚ
  let gₚ : (E → Localization.AtPrime p) →ₐ[Localization.AtPrime p] F → Localization.AtPrime p :=
    IsLocalization.mapₐ p.primeCompl (Localization.AtPrime p)
      (E → Localization.AtPrime p)
      (F → Localization.AtPrime p) (.compRight R R σ)
  have : fₚ = gₚ := by
    rw [hσ]
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid (E → R) p.primeCompl)
    ext x i
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
      AlgHom.compRight_apply, IsLocalization.mapₐ_coe, IsLocalization.map_eq, gₚ]
    rfl
  obtain ⟨⟨r, hr⟩, heq⟩ := AlgHom.exists_cover_eq_of_eq _ _ _ _ f (.compRight R R σ) this
  exact ⟨r, hr, σ, heq⟩

alias AlgHom.exists_cover_eq_compRight'' := s5_AlgHom_exists_cover_eq_compRight''

open AlgHom in
open Localization in
private lemma s5_AlgHom_exists_cover_eq_compRight''₂ {R : Type*} {E F : Type u} [Finite E] [Finite F] [CommRing R] (f g : (E → R) →ₐ[R] F → R)
    (p : Ideal R) [p.IsPrime] :
    ∃ r ∉ p, ∃ (σ τ : F → E),
      Algebra.TensorProduct.map (.id (Away r) (Away r)) f =
        Algebra.TensorProduct.map (.id (Away r) (Away r)) (.compRight _ _ σ) ∧
      Algebra.TensorProduct.map (.id (Away r) (Away r)) g =
        Algebra.TensorProduct.map (.id (Away r) (Away r)) (.compRight _ _ τ) := by
  obtain ⟨r, hr, σ, hσ⟩ := AlgHom.exists_cover_eq_compRight'' f p
  obtain ⟨r', hr', τ, hτ⟩ := AlgHom.exists_cover_eq_compRight'' g p
  let : Algebra (Localization.Away r) (Localization.Away (r * r')) := by
    refine (IsLocalization.Away.lift r (g := algebraMap R _) ?_).toAlgebra
    apply isUnit_of_mul_isUnit_left (y := algebraMap _ _ r')
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (r * r')
  let : Algebra (Localization.Away r') (Localization.Away (r * r')) := by
    refine (IsLocalization.Away.lift r' (g := algebraMap R _) ?_).toAlgebra
    apply isUnit_of_mul_isUnit_right (x := algebraMap _ _ r)
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (r * r')
  have : IsScalarTower R (Away r) (Localization.Away (r * r')) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    simp only [RingHom.algebraMap_toAlgebra, IsLocalization.Away.lift_eq]
  have : IsScalarTower R (Away r') (Localization.Away (r * r')) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    simp only [RingHom.algebraMap_toAlgebra, IsLocalization.Away.lift_eq]
  let eE : Localization.Away (r * r') ⊗[R] (E → R) ≃ₐ[Localization.Away (r * r')]
      Localization.Away (r * r') ⊗[Away r] (Localization.Away r ⊗[R] (E → R)) :=
    (Algebra.TensorProduct.cancelBaseChange _ _ _ _ _).symm
  let eF : Localization.Away (r * r') ⊗[R] (F → R) ≃ₐ[Localization.Away (r * r')]
      Localization.Away (r * r') ⊗[Away r] (Localization.Away r ⊗[R] (F → R)) :=
    (Algebra.TensorProduct.cancelBaseChange _ _ _ _ _).symm
  let eE' : Localization.Away (r * r') ⊗[R] (E → R) ≃ₐ[Localization.Away (r * r')]
      Localization.Away (r * r') ⊗[Away r'] (Localization.Away r' ⊗[R] (E → R)) :=
    (Algebra.TensorProduct.cancelBaseChange _ _ _ _ _).symm
  let eF' : Localization.Away (r * r') ⊗[R] (F → R) ≃ₐ[Localization.Away (r * r')]
      Localization.Away (r * r') ⊗[Away r'] (Localization.Away r' ⊗[R] (F → R)) :=
    (Algebra.TensorProduct.cancelBaseChange _ _ _ _ _).symm
  have heq (u : (E → R) →ₐ[R] F → R) : Algebra.TensorProduct.map
      (AlgHom.id (Away (r * r')) (Away (r * r'))) u =
      eF.symm.toAlgHom.comp ((Algebra.TensorProduct.map (.id _ _)
        (Algebra.TensorProduct.map (.id _ _) u)).comp eE.toAlgHom) := by
    ext
    simp [eF, eE]
  have heq' (u : (E → R) →ₐ[R] F → R) : Algebra.TensorProduct.map
      (AlgHom.id (Away (r * r')) (Away (r * r'))) u =
      eF'.symm.toAlgHom.comp ((Algebra.TensorProduct.map (.id _ _)
        (Algebra.TensorProduct.map (.id _ _) u)).comp eE'.toAlgHom) := by
    ext
    simp [eF', eE']
  refine ⟨r * r', ?_, σ, τ, ?_, ?_⟩
  · intro hr
    cases Ideal.IsPrime.mem_or_mem inferInstance hr <;> contradiction
  · rw [heq, hσ, ← heq]
  · rw [heq', hτ, ← heq']

alias AlgHom.exists_cover_eq_compRight''₂ := s5_AlgHom_exists_cover_eq_compRight''₂

end

lemma Algebra.FiniteEtale.equalizer_fun {R : Type u} {E F : Type} [CommRing R] [Finite E] [Finite F]
    (f g : (E → R) →ₐ[R] (F → R)) :
    Algebra.FiniteEtale R (AlgHom.equalizer f g) := by
  apply Algebra.FiniteEtale.of_exists_of_isPrime
  intro p hp
  obtain ⟨r, hr, σ, τ, hσ, hτ⟩ := AlgHom.exists_cover_eq_compRight''₂ f g p
  use r, hr
  set A := Localization.Away r
  let f' : A ⊗[R] (E → R) →ₐ[A] A ⊗[R] (F → R) := Algebra.TensorProduct.map (.id _ _) f
  let g' : A ⊗[R] (E → R) →ₐ[A] A ⊗[R] (F → R) := Algebra.TensorProduct.map (.id _ _) g
  let cong₁ : A ⊗[R] AlgHom.equalizer f g ≃ₐ[A] AlgHom.equalizer f' g' :=
    AlgHom.tensorEqualizerEquiv A A f g
  let T := AlgHom.equalizer
    (TensorProduct.map (.id A A) (.compRight R R σ))
    (TensorProduct.map (.id A A) (.compRight R R τ))
  let cong₂ : AlgHom.equalizer f' g' ≃ₐ[A] T := AlgHom.equalizerCongrOfEq hσ hτ
  let cong₃ : T ≃ₐ[A] A ⊗[R] AlgHom.equalizer (AlgHom.compRight R R σ) (AlgHom.compRight R R τ) :=
    (AlgHom.tensorEqualizerEquiv A A _ _).symm
  let cong : A ⊗[R] AlgHom.equalizer f g ≃ₐ[A] A ⊗[R]
      AlgHom.equalizer (AlgHom.compRight R R σ) (AlgHom.compRight R R τ) :=
    cong₁.trans (cong₂.trans cong₃)
  have : FiniteEtale
      A (A ⊗[R] ↥(AlgHom.equalizer (AlgHom.compRight R R σ) (AlgHom.compRight R R τ))) := by
    constructor
  apply Algebra.FiniteEtale.of_equiv cong.symm

lemma Algebra.FiniteEtale.equalizer_of_isFiniteSplit {R S T : Type u} [CommRing R]
    [CommRing S] [CommRing T] [Algebra R S]
    [Algebra R T] [Algebra.IsFiniteSplit R S] [Algebra.IsFiniteSplit R T] (f g : S →ₐ[R] T) :
    Algebra.FiniteEtale R (AlgHom.equalizer f g) := by
  obtain ⟨n, ⟨eS⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun R S
  obtain ⟨m, ⟨eT⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun R T
  let f' : (Fin n → R) →ₐ[R] Fin m → R := eT.toAlgHom.comp (f.comp eS.symm)
  let g' : (Fin n → R) →ₐ[R] Fin m → R := eT.toAlgHom.comp (g.comp eS.symm)
  have : Algebra.FiniteEtale R (AlgHom.equalizer f' g') :=
    Algebra.FiniteEtale.equalizer_fun f' g'
  let cong : AlgHom.equalizer f g ≃ₐ[R] AlgHom.equalizer f' g' :=
    AlgHom.equalizerCongr eS eT
      (by
        apply AlgHom.ext
        intro x
        exact (congrArg (fun y => eT (f y)) (eS.symm_apply_apply x)).symm)
      (by
        apply AlgHom.ext
        intro x
        exact (congrArg (fun y => eT (g y)) (eS.symm_apply_apply x)).symm)
  exact Algebra.FiniteEtale.of_equiv cong.symm

lemma Algebra.FiniteEtale.equalizer_of_rankAtStalk_eq {R S T : Type u} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T]
    [Module.Finite R S] [Module.Finite R T] [Algebra.Etale R S] [Algebra.Etale R T]
    {n m : ℕ} (hn : Module.rankAtStalk (R := R) S = n) (hm : Module.rankAtStalk (R := R) T = m)
    (f g : S →ₐ[R] T) :
    Algebra.FiniteEtale R (AlgHom.equalizer f g) := by
  wlog hS : Algebra.IsFiniteSplit R S
  · obtain ⟨A, _, _, _, _, _, hA⟩ := Algebra.IsFiniteSplit.exists_tensorProduct_of_etale hn
    let f' : A ⊗[R] S →ₐ[A] A ⊗[R] T := Algebra.TensorProduct.map (AlgHom.id _ _) f
    let g' : A ⊗[R] S →ₐ[A] A ⊗[R] T := Algebra.TensorProduct.map (AlgHom.id _ _) g
    let cong : A ⊗[R] AlgHom.equalizer f g ≃ₐ[A] AlgHom.equalizer f' g' :=
      AlgHom.tensorEqualizerEquiv A A f g
    have : Algebra.FiniteEtale A (AlgHom.equalizer f' g') := by
      apply this (n := n) (m := m)
      · ext p
        rw [Module.rankAtStalk_baseChange, hn]
        rfl
      · ext p
        rw [Module.rankAtStalk_baseChange, hm]
        rfl
      exact hA
    have : Algebra.FiniteEtale A (A ⊗[R] AlgHom.equalizer f g) :=
      Algebra.FiniteEtale.of_equiv cong.symm
    exact Algebra.FiniteEtale.of_finiteEtale_tensorProduct_of_faithfullyFlat A
  clear n hn
  wlog hT : Algebra.IsFiniteSplit R T
  · obtain ⟨A, _, _, _, _, _, hA⟩ := Algebra.IsFiniteSplit.exists_tensorProduct_of_etale hm
    let f' : A ⊗[R] S →ₐ[A] A ⊗[R] T := Algebra.TensorProduct.map (AlgHom.id _ _) f
    let g' : A ⊗[R] S →ₐ[A] A ⊗[R] T := Algebra.TensorProduct.map (AlgHom.id _ _) g
    let cong : A ⊗[R] AlgHom.equalizer f g ≃ₐ[A] AlgHom.equalizer f' g' :=
      AlgHom.tensorEqualizerEquiv A A f g
    have : Algebra.FiniteEtale A (AlgHom.equalizer f' g') := by
      apply this (m := m)
      · ext p
        rw [Module.rankAtStalk_baseChange, hm]
        rfl
      · infer_instance
      · exact hA
    have : Algebra.FiniteEtale A (A ⊗[R] AlgHom.equalizer f g) :=
      Algebra.FiniteEtale.of_equiv cong.symm
    exact Algebra.FiniteEtale.of_finiteEtale_tensorProduct_of_faithfullyFlat A
  apply Algebra.FiniteEtale.equalizer_of_isFiniteSplit

theorem Algebra.Etale.equalizer {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T]
    [Module.Finite R S] [Module.Finite R T] [Algebra.Etale R S] [Algebra.Etale R T]
    (f g : S →ₐ[R] T) :
    Algebra.FiniteEtale R (AlgHom.equalizer f g) := by
  wlog h : ∃ (n : ℕ), Module.rankAtStalk (R := R) S = n
  · apply Algebra.FiniteEtale.of_exists_of_isPrime
    intro p hp
    obtain ⟨r, hr, hn⟩ := Algebra.exists_cover_rankAtStalk_eq S p
    use r, hr
    let A := Localization.Away r
    let f' : A ⊗[R] S →ₐ[A] A ⊗[R] T := Algebra.TensorProduct.map (AlgHom.id _ _) f
    let g' : A ⊗[R] S →ₐ[A] A ⊗[R] T := Algebra.TensorProduct.map (AlgHom.id _ _) g
    let cong : A ⊗[R] AlgHom.equalizer f g ≃ₐ[A] AlgHom.equalizer f' g' :=
      AlgHom.tensorEqualizerEquiv A A f g
    have : Algebra.FiniteEtale A (AlgHom.equalizer f' g') := by
      apply this
      use Module.rankAtStalk S ⟨p, hp⟩
    exact Algebra.FiniteEtale.of_equiv (S := AlgHom.equalizer f' g') cong.symm
  obtain ⟨n, hn⟩ := h
  wlog h : ∃ (m : ℕ), Module.rankAtStalk (R := R) T = m
  · apply Algebra.FiniteEtale.of_exists_of_isPrime
    intro p hp
    obtain ⟨r, hr, hm⟩ := Algebra.exists_cover_rankAtStalk_eq T p
    use r, hr
    let A := Localization.Away r
    let f' : A ⊗[R] S →ₐ[A] A ⊗[R] T := Algebra.TensorProduct.map (AlgHom.id _ _) f
    let g' : A ⊗[R] S →ₐ[A] A ⊗[R] T := Algebra.TensorProduct.map (AlgHom.id _ _) g
    let cong : A ⊗[R] AlgHom.equalizer f g ≃ₐ[A] AlgHom.equalizer f' g' :=
      AlgHom.tensorEqualizerEquiv A A f g
    have : Algebra.FiniteEtale A (AlgHom.equalizer f' g') := by
      apply this (n := n)
      · ext p
        rw [Module.rankAtStalk_baseChange, hn]
        rfl
      · use (Module.rankAtStalk T ⟨p, hp⟩)
    exact Algebra.FiniteEtale.of_equiv (S := AlgHom.equalizer f' g') cong.symm
  obtain ⟨m, hm⟩ := h
  apply Algebra.FiniteEtale.equalizer_of_rankAtStalk_eq hn hm

end Src_DotTwoTamePort029
