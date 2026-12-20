import Mathlib

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- LiftSupport.lean
section
noncomputable section

namespace TarskiLift.Support

namespace TranscendenceEtale
universe u

abbrev polynomialEvaluationAlgebra (k : Type*) {K ι : Type*}
    [CommSemiring k] [CommSemiring K] [Algebra k K] (v : ι → K) :
    Algebra (MvPolynomial ι k) K :=
  (MvPolynomial.aeval v).toRingHom.toAlgebra

theorem polynomialEvaluation_isScalarTower (k : Type*) {K ι : Type*}
    [CommSemiring k] [CommSemiring K] [Algebra k K] (v : ι → K) :
    letI := polynomialEvaluationAlgebra k v
    IsScalarTower k (MvPolynomial ι k) K := by
  let := polynomialEvaluationAlgebra k v
  apply IsScalarTower.of_algebraMap_eq
  intro c
  exact ((MvPolynomial.aeval v).commutes c).symm

theorem formallyEtale_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : e.toRingHom.FormallyEtale := by
  let : Algebra R S := e.toRingHom.toAlgebra
  change Algebra.FormallyEtale R S
  let e' : R ≃ₐ[R] S := { e with commutes' := fun _ => rfl }
  exact Algebra.FormallyEtale.of_equiv e'

open scoped IntermediateField.algebraAdjoinAdjoin in

theorem formallyEtale_polynomialEvaluation
    {k K ι : Type u} [Field k] [Field K] [Algebra k K]
    {v : ι → K} (hv : AlgebraicIndependent k v)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range v)) K] :
    letI := polynomialEvaluationAlgebra k v
    Algebra.FormallyEtale (MvPolynomial ι k) K := by
  change (MvPolynomial.aeval (R := k) v).toRingHom.FormallyEtale
  let A := Algebra.adjoin k (Set.range v)
  let F := IntermediateField.adjoin k (Set.range v)
  have hPA : hv.aevalEquiv.toRingHom.FormallyEtale :=
    formallyEtale_ringEquiv hv.aevalEquiv.toRingEquiv
  have hAF : (algebraMap A F).FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr
      (Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A))
  have hFK : (algebraMap F K).FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr
      (Algebra.FormallyEtale.of_isSeparable F K)
  have hc := (hPA.comp hAF).comp hFK
  have hcomp : (algebraMap F K).comp
      ((algebraMap A F).comp hv.aevalEquiv.toRingHom) =
        (MvPolynomial.aeval v).toRingHom := by
    apply RingHom.ext
    intro p
    change algebraMap F K (algebraMap A F (hv.aevalEquiv p)) = MvPolynomial.aeval v p
    rw [← IsScalarTower.algebraMap_apply A F K]
    exact hv.algebraMap_aevalEquiv p
  simpa only [hcomp] using hc

end TranscendenceEtale

namespace DifferentialDimension
open Module
open scoped TensorProduct

universe u

section EtalePolynomial

variable (k K ι : Type u) [Field k] [Field K] [Algebra k K]
variable [Algebra (MvPolynomial ι k) K] [IsScalarTower k (MvPolynomial ι k) K]
variable [Algebra.FormallyEtale (MvPolynomial ι k) K]

def kaehlerPolynomialEtaleBasis : Basis ι K Ω[K⁄k] :=
  ((KaehlerDifferential.mvPolynomialBasis k ι).baseChange K).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial ι k) K)

end EtalePolynomial

section FinitelyGeneratedFields

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
variable [PerfectField k] [Algebra.EssFiniteType k K]

theorem exists_transcendenceBasis_kaehlerBasis :
    ∃ s : Finset K, IsTranscendenceBasis k ((↑) : s → K) ∧
      Nonempty (Basis s K Ω[K⁄k]) := by
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  have hset : Set.range ((↑) : s → K) = (s : Set K) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  let : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ((↑) : s → K))) K := by
    rw [hset]
    exact hsep
  let : Algebra (MvPolynomial s k) K := TranscendenceEtale.polynomialEvaluationAlgebra k ((↑) : s → K)
  let : IsScalarTower k (MvPolynomial s k) K :=
    TranscendenceEtale.polynomialEvaluation_isScalarTower k ((↑) : s → K)
  let : Algebra.FormallyEtale (MvPolynomial s k) K :=
    TranscendenceEtale.formallyEtale_polynomialEvaluation hs.1
  exact ⟨s, hs, ⟨kaehlerPolynomialEtaleBasis k K s⟩⟩

theorem kaehler_rank_eq_trdeg : Module.rank K Ω[K⁄k] = Algebra.trdeg k K := by
  obtain ⟨s, hs, ⟨b⟩⟩ := exists_transcendenceBasis_kaehlerBasis k K
  exact b.mk_eq_rank''.symm.trans hs.cardinalMk_eq_trdeg

end FinitelyGeneratedFields

end DifferentialDimension

namespace TranscendenceDrop
open Function Algebra Cardinal

universe u v w

variable {k : Type v} [Field k]
variable {A B : Type u} [CommRing A] [IsDomain A] [CommRing B]
variable [Algebra k A] [Algebra k B]

theorem injective_of_transcendenceBasis_image_independent
    {ι : Type w} {x : ι → A} (f : A →ₐ[k] B)
    (hx : IsTranscendenceBasis k x)
    (hfx : AlgebraicIndependent k (f ∘ x)) : Function.Injective f := by
  let S := Algebra.adjoin k (Set.range x)
  let : Algebra A B := f.toRingHom.toAlgebra
  let : Algebra.IsAlgebraic S A := hx.isAlgebraic
  have heval : MvPolynomial.aeval (f ∘ x) = f.comp (MvPolynomial.aeval x) := by
    ext i
    simp
  have hinj : Function.Injective (algebraMap S B) := by
    intro a b hab
    obtain ⟨p, rfl⟩ := hx.1.aevalEquiv.surjective a
    obtain ⟨q, rfl⟩ := hx.1.aevalEquiv.surjective b
    have hpq : p = q := by
      apply hfx
      rw [heval]
      change f (MvPolynomial.aeval x p) = f (MvPolynomial.aeval x q)
      exact hab
    exact congrArg hx.1.aevalEquiv hpq
  change Function.Injective (algebraMap A B)
  exact Algebra.IsAlgebraic.injective_tower_top (R := S) A hinj

variable [IsDomain B]

theorem trdeg_lt_of_surjective_not_injective
    (f : A →ₐ[k] B) (hf : Function.Surjective f) (hni : ¬ Function.Injective f)
    (hfin : Algebra.trdeg k A < ℵ₀) : Algebra.trdeg k B < Algebra.trdeg k A := by
  apply lt_of_not_ge
  intro hge
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k B
  choose x hx using (fun b : s => hf b.val)
  have hcomp : f ∘ x = (Subtype.val : s → B) := funext hx
  have hfx : AlgebraicIndependent k (f ∘ x) := by
    rw [hcomp]
    exact hs.1
  have hxind : AlgebraicIndependent k x := hfx.of_comp f
  have hxbasis : IsTranscendenceBasis k x :=
    hxind.isTranscendenceBasis_of_trdeg_le hfin
      (hge.trans_eq hs.cardinalMk_eq_trdeg.symm)
  exact hni (injective_of_transcendenceBasis_image_independent f hxbasis hfx)

end TranscendenceDrop

section Jacobian
open MvPolynomial

variable {K L σ : Type*} [Field K] [Field L] [Algebra K L]
variable [Fintype σ] [DecidableEq σ]

theorem derivation_mv_aeval {M : Type*} [AddCommGroup M] [Module L M]
    [Module K M] [IsScalarTower K L M] (D : Derivation K L M)
    (a : σ → L) (p : MvPolynomial σ K) :
    D (aeval a p)=∑ i : σ,aeval a (pderiv i p) • D (a i) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add,hp,hq,add_smul,Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp only [map_mul,aeval_X,D.leibniz,hp,pderiv_mul,map_add,add_smul,
      Finset.sum_add_distrib]
    rw [Finset.smul_sum]
    apply Eq.trans _ (add_comm _ _)
    congr 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i hi hik
        simp [pderiv_X,Ne.symm hik]
      · simp
    · apply Finset.sum_congr rfl
      intro i hi
      rw [mul_smul,smul_comm]

theorem matrix_module_kernel_zero {M : Type*} [AddCommGroup M] [Module L M]
    (J : Matrix σ σ L) (hJ : J.det≠0) (v : σ → M)
    (hv : ∀ k,∑ i : σ,J k i • v i=0) : ∀ i,v i=0 := by
  intro i
  have h : J.det • v i=0 := by
    calc
      J.det • v i = ∑ j : σ,(J.adjugate*J) i j • v j := by
        rw [Matrix.adjugate_mul]
        simp [Matrix.smul_apply,Matrix.one_apply]
      _ = ∑ k : σ,J.adjugate i k • (∑ j : σ,J k j • v j) := by
        simp only [Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,mul_smul]
        rw [Finset.sum_comm]
      _ = 0 := by simp only [hv,smul_zero,Finset.sum_const_zero]
  exact (smul_eq_zero.mp h).resolve_left hJ

end Jacobian

end TarskiLift.Support
end
end

-- LiftJacobian.lean
section
noncomputable section
namespace TarskiLift
open MvPolynomial
variable {n l : ℕ}

abbrev Coordinates (n l : ℕ) := Fin n ⊕ Fin l
abbrev Equations (n l : ℕ) := Fin n → MvPolynomial (Coordinates n l) ℚ

def expJac {A : Type} [CommRing A] [Algebra ℚ A] (g : Fin l → Fin n)
    (P : Equations n l) (z : Coordinates n l → A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun k j ↦ aeval z (pderiv (.inl j) (P k)) +
    ∑ i, if g i = j then aeval z (pderiv (.inr i) (P k)) * z (.inr i) else 0

theorem map_expJac_det {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (f : A →ₐ[ℚ] B)
    (g : Fin l → Fin n) (P : Equations n l) (z : Coordinates n l → A) :
    f (expJac g P z).det = (expJac g P (f ∘ z)).det := by
  rw [f.map_det]
  congr 1
  ext
  simp [expJac, map_sum, apply_ite f, comp_aeval_apply, Function.comp_def]

section Field
variable {E : Type} [Field E] [CharZero E]

theorem kernel_expJac {V : Type} [AddCommGroup V] [Module E V]
    (g : Fin l → Fin n) (P : Equations n l) (z : Coordinates n l → E)
    (hreg : (expJac g P z).det ≠ 0) (v : Coordinates n l → V)
    (he : ∀ i, v (.inr i) = z (.inr i) • v (.inl (g i)))
    (hP : ∀ k, (∑ j, aeval z (pderiv j (P k)) • v j) = 0) :
    ∀ j, v j = 0 := by
  have h : ∀ j, v (.inl j) = 0 := by
    apply Support.matrix_module_kernel_zero (expJac g P z) hreg (fun j ↦ v (.inl j))
    intro k
    have hk := hP k
    rw [Fintype.sum_sum_type] at hk
    simp only [expJac, Matrix.of_apply, add_smul, Finset.sum_add_distrib, Finset.sum_smul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp [ite_smul, mul_smul, ← he, hk]
  rintro (j|i)
  · exact h j
  · rw [he, h, smul_zero]

theorem span_defects (g : Fin l → Fin n) (P : Equations n l)
    (z : Coordinates n l → E)
    (hz : ∀ k, aeval z (P k) = 0) (hreg : (expJac g P z).det ≠ 0)
    (hgen : IntermediateField.adjoin ℚ (Set.range z) = ⊤) :
    let D := KaehlerDifferential.D ℚ E
    Submodule.span E (Set.range fun i : Fin l ↦
      D (z (.inr i)) - z (.inr i) • D (z (.inl (g i)))) = ⊤ := by
  intro D
  let S := Submodule.span E (Set.range fun i : Fin l ↦
    D (z (.inr i)) - z (.inr i) • D (z (.inl (g i))))
  have hd : ∀ j, S.mkQ (D (z j)) = 0 := by
    apply kernel_expJac g P z hreg (fun j ↦ S.mkQ (D (z j)))
    · intro i
      rw [← sub_eq_zero, ← map_smul, ← map_sub, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span (Set.mem_range_self i)
    · intro k
      rw [show (∑ j, aeval z (pderiv j (P k)) • S.mkQ (D (z j))) =
          S.mkQ (∑ j, aeval z (pderiv j (P k)) • D (z j)) by simp only [map_sum, map_smul],
        ← Support.derivation_mv_aeval, hz, map_zero, map_zero]
  have hD : ∀ x : E, D x ∈ S := by
    intro x
    have hx : x ∈ IntermediateField.adjoin ℚ (Set.range z) := by simp [hgen]
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact (Submodule.Quotient.mk_eq_zero S).mp (hd i)
    | algebraMap r => rw [D.map_algebraMap]; exact S.zero_mem
    | add x y _ _ ihx ihy => rw [map_add]; exact S.add_mem ihx ihy
    | inv x _ ih => rw [Derivation.leibniz_inv]; exact S.smul_mem _ ih
    | mul x y _ _ ihx ihy =>
      rw [D.leibniz]
      exact S.add_mem (S.smul_mem _ ihy) (S.smul_mem _ ihx)
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact hD x

theorem trdeg_le_of_regular (g : Fin l → Fin n) (P : Equations n l)
    (z : Coordinates n l → E) (hz : ∀ k, aeval z (P k) = 0)
    (hreg : (expJac g P z).det ≠ 0) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z)) ≤ l := by
  let F := IntermediateField.adjoin ℚ (Set.range z)
  let w : Coordinates n l → F := fun i ↦ ⟨z i, IntermediateField.subset_adjoin ℚ _
    (Set.mem_range_self i)⟩
  have hw (k : Fin n) : aeval w (P k) = 0 := by
    apply F.val.injective
    change F.val (aeval w (P k)) = F.val 0
    exact (comp_aeval_apply w F.val (P k)).trans ((hz k).trans (map_zero F.val).symm)
  have hwreg : (expJac g P w).det ≠ 0 := by
    intro h
    apply hreg
    change (expJac g P (F.val ∘ w)).det = 0
    exact (map_expJac_det F.val g P w).symm.trans
      ((congrArg F.val h).trans (map_zero F.val))
  have hwgen : IntermediateField.adjoin ℚ (Set.range w) = ⊤ := by
    apply top_unique
    rintro ⟨x, hx⟩ hmem
    clear hmem
    change x ∈ IntermediateField.adjoin ℚ (Set.range z) at hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
    | algebraMap r => exact IntermediateField.algebraMap_mem _ r
    | add x y _ _ ihx ihy => exact add_mem ihx ihy
    | mul x y _ _ ihx ihy => exact mul_mem ihx ihy
    | inv x _ ih => exact inv_mem ih
  let : Algebra.EssFiniteType ℚ F := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range z))
  rw [← Support.DifferentialDimension.kaehler_rank_eq_trdeg ℚ F, ← rank_top F Ω[F⁄ℚ],
    ← span_defects g P w hw hwreg hwgen]
  exact (rank_span_le _).trans (Cardinal.mk_range_le.trans_eq (by simp))

end Field

end TarskiLift
end
end

-- RegularReal.lean
section
noncomputable section
namespace TarskiLift
open MvPolynomial Filter
open scoped Topology
variable {n l : ℕ}

def graph {K : Type} (e : K → K) (g : Fin l → Fin n) (x : Fin n → K) :
    Coordinates n l → K := Sum.elim x (e ∘ x ∘ g)

def system {K : Type} [Field K] [CharZero K] (e : K → K) (g : Fin l → Fin n)
    (P : Equations n l) (x : Fin n → K) : Fin n → K :=
  fun k ↦ aeval (graph e g x) (P k)

theorem hasStrictFDerivAt_aeval {ι : Type} [Fintype ι]
    (x : Fin n → ℝ) (z : (Fin n → ℝ) → ι → ℝ)
    (d : ι → (Fin n → ℝ) →L[ℝ] ℝ)
    (hd : ∀ i, HasStrictFDerivAt (fun y ↦ z y i) (d i) x) (p : MvPolynomial ι ℚ) :
    HasStrictFDerivAt (fun y ↦ aeval (z y) p) (∑ i, aeval (z x) (pderiv i p) • d i) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [aeval_C, pderiv_C, map_zero, zero_smul, Finset.sum_const_zero]
    exact hasStrictFDerivAt_const _ _
  | add p q hp hq =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p k hp =>
    simp only [map_mul, aeval_X, pderiv_mul, map_add, add_smul, Finset.sum_add_distrib]
    convert! hp.mul (hd k) using 1
    rw [Finset.smul_sum, add_comm]
    congr 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        simp [pderiv_X, Ne.symm hik]
      · simp
    · apply Finset.sum_congr rfl
      intro i _
      rw [mul_smul, smul_comm]

theorem regular_deriv (g : Fin l → Fin n) (P : Equations n l) (x : Fin n → ℝ)
    (hreg : (expJac g P (graph Real.exp g x)).det ≠ 0) :
    ∃ e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
      HasStrictFDerivAt (system Real.exp g P) (e : _ →L[ℝ] _) x := by
  let z := graph Real.exp g
  let d : Coordinates n l → (Fin n → ℝ) →L[ℝ] ℝ :=
    Sum.elim (fun j ↦ ContinuousLinearMap.proj j)
      (fun i ↦ Real.exp (x (g i)) • ContinuousLinearMap.proj (g i))
  have hd : ∀ i, HasStrictFDerivAt (fun y ↦ z y i) (d i) x := by
    rintro (j|i)
    · exact hasStrictFDerivAt_apply j x
    · exact (hasStrictFDerivAt_apply (g i) x).exp
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun k ↦ ∑ i, aeval (z x) (pderiv i (P k)) • d i
  have hD : HasStrictFDerivAt (system Real.exp g P) L x := by
    apply hasStrictFDerivAt_pi''
    intro k
    exact hasStrictFDerivAt_aeval x z d hd (P k)
  have hinj : Function.Injective L := by
    refine injective_iff_map_eq_zero L |>.mpr ?_
    intro v hv
    have h : ∀ i, d i v = 0 := by
      apply kernel_expJac g P (z x) hreg (fun i ↦ d i v)
      · intro i
        rfl
      · intro k
        have hk := congrFun hv k
        simpa only [L, ContinuousLinearMap.pi_apply, sum_apply,
          smul_apply, Pi.zero_apply] using hk
    exact funext (fun j ↦ h (.inl j))
  exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv,hD⟩

theorem regular_isolated (g : Fin l → Fin n) (P : Equations n l) (x : Fin n → ℝ)
    (hreg : (expJac g P (graph Real.exp g x)).det ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, (∀ i, |y i - x i| ≤ r) →
      system Real.exp g P y = system Real.exp g P x → y = x := by
  obtain ⟨e,he⟩ := regular_deriv g P x hreg
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he.eventually_left_inverse
  refine ⟨r,hr,fun y hy h ↦ ?_⟩
  have hd : y ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le]
    simpa [Real.norm_eq_abs] using hy
  have hh := hr' hd
  change he.localInverse _ _ _ (system Real.exp g P y) = y at hh
  rw [h, he.localInverse_apply_image] at hh
  exact hh.symm

end TarskiLift
end
end
