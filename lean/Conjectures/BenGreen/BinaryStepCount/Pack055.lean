import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Conjectures.BenGreen.BinaryStepCount.Pack008
import Conjectures.BenGreen.BinaryStepCount.Pack018
import Conjectures.BenGreen.BinaryStepCount.Pack032
import Conjectures.BenGreen.BinaryStepCount.Pack052

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/GaussianCoisometry.lean
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace Green17

 
theorem stdGaussian_map_coisometry {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (L : E →L[ℝ] F) (hL : ∀ t : F, L (L.adjoint t) = t) :
    (stdGaussian E).map L = stdGaussian F := by
  apply Measure.ext_of_charFun
  funext t
  have hpair (x : E) : ⟪L x, t⟫ = ⟪x, L.adjoint t⟫ :=
    (L.adjoint_inner_right x t).symm
  have hn : ‖L.adjoint t‖^2 = ‖t‖^2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← hpair, hL]
  calc
    _ = charFun (stdGaussian E) (L.adjoint t) := by
      rw [charFun_apply, charFun_apply, integral_map L.continuous.aemeasurable (by fun_prop)]
      simp_rw [hpair]
    _ = _ := by
      rw [charFun_stdGaussian, charFun_stdGaussian]
      exact congrArg Complex.exp (by exact_mod_cast (congrArg (fun u : ℝ => -u/2) hn))

end Green17
end

-- Green17/TernaryRotationAlgebra.lean
section
open scoped BigOperators
namespace Green17.PhaseHaar

 
noncomputable def rotationMatrix (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun a b => if a = b then 1/2 else if a = 0 then s else -s

theorem rotationMatrix_cube (s : ℝ) (hs : s^2 = 3/4) :
    rotationMatrix s ^ 3 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [pow_succ,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two,rotationMatrix] <;>
    nlinarith [congrArg (fun z : ℝ => z * s) hs]

theorem rotationMatrix_six (s : ℝ) (hs : s^2 = 3/4) :
    rotationMatrix s ^ 6 = 1 := by
  rw [show (6:ℕ) = 3*2 from rfl, pow_mul, rotationMatrix_cube _ hs]
  simp

theorem rotationMatrix_transpose_mul_self (s : ℝ) (hs : s^2 = 3/4) :
    (rotationMatrix s).transpose * rotationMatrix s = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two,rotationMatrix] <;> nlinarith

theorem rotationMatrix_transpose_eq_pow (s : ℝ) (hs : s^2 = 3/4) :
    (rotationMatrix s).transpose = rotationMatrix s ^ 5 := by
  calc
    _ = (rotationMatrix s).transpose * rotationMatrix s ^ 6 := by rw [rotationMatrix_six _ hs,mul_one]
    _ = _ := by rw [show (6:ℕ) = 5 + 1 by decide,pow_succ',← mul_assoc,
      rotationMatrix_transpose_mul_self _ hs,one_mul]

noncomputable def centeredScore2 (a b : ℝ) (k : Fin 2) (x : Fin 3) : ℝ :=
  if k = 0 then if x = 0 then a else if x = 1 then -a else 0
  else if x = 2 then -2*b else b

set_option maxHeartbeats 1000000 in

 

theorem centeredScore2_role_gram (a b : ℝ) (ha : a^2 = 3/2) (hb : b^2 = 1/2)
    (j l : Fin 3) (k m : Fin 2) :
    (∑ x : Fin 3, (1/6 : ℝ) *
      (centeredScore2 a b k x * centeredScore2 a b m x +
        centeredScore2 a b k (x+j) * centeredScore2 a b m (x+l))) =
      (if j = l then (1 : Matrix (Fin 2) (Fin 2) ℝ) else
        (1/2 : ℝ) • (if l = j+1 then rotationMatrix (a*b) else (rotationMatrix (a*b)).transpose)) k m := by
  fin_cases j <;> fin_cases l <;> fin_cases k <;> fin_cases m <;>
    norm_num [Fin.sum_univ_three,centeredScore2,rotationMatrix,Matrix.one_apply,
      Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul] <;> nlinarith

end Green17.PhaseHaar
end

-- Green17/HybridThirdMoment.lean
section
open MeasureTheory
namespace Green17

 
theorem integral_third_le_influence {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : X → ℝ) {C I : ℝ}
    (hf : MemLp (fun x => |f x|) (ENNReal.ofReal 2) μ)
    (hf₂ : MemLp (fun x => (f x)^2) (ENNReal.ofReal 2) μ)
    (hC : 0 ≤ C) (hI : 0 ≤ I)
    (hvar : (∫ x, (f x)^2 ∂μ) ≤ I)
    (hfourth : (∫ x, (f x)^4 ∂μ) ≤ C^2 * I^2) :
    (∫ x, |f x|^3 ∂μ) ≤ C * (I * Real.sqrt I) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
    (Filter.Eventually.of_forall fun x => abs_nonneg (f x))
    (Filter.Eventually.of_forall fun x => sq_nonneg (f x)) hf hf₂
  simp only [← Real.sqrt_eq_rpow] at hh
  have heq : (fun x => |f x| * (f x)^2) = fun x => |f x|^3 := by
    funext x
    calc
      _ = |f x| * |f x|^2 := by rw [sq_abs]
      _ = _ := by ring
  simp only [Real.rpow_two, sq_abs, ← pow_mul, Nat.reduceMul, heq] at hh
  calc
    _ ≤ Real.sqrt (∫ x, (f x)^2 ∂μ) * Real.sqrt (∫ x, (f x)^4 ∂μ) := hh
    _ ≤ Real.sqrt I * Real.sqrt (C^2 * I^2) :=
      mul_le_mul (Real.sqrt_le_sqrt hvar) (Real.sqrt_le_sqrt hfourth)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← mul_pow, Real.sqrt_sq (mul_nonneg hC hI)]
      ring

end Green17
end

-- Green17/TernaryRoleGaussianGram.lean
section
open Matrix MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17

 
noncomputable def ternaryRoleGaussianMatrix (j : Fin 3) :
    Matrix ternaryPhaseSupport (Fin 2) ℝ :=
  fun a k => Real.sqrt ((ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a}) *
    ternaryNoiseScore k.succ (a.val j)

theorem ternaryPhase_role_sum (j : Fin 3) (g : Fin 3 → ℝ) :
    (∑ a : ternaryPhaseSupport,
      (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a} * g (a.val j)) =
      ∑ b, ternaryNoiseWeight b * g b := by
  classical
  let u := fun a : ternaryPhaseSupport =>
    (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a}
  change (∑ a, u a * g (a.val j)) = _
  calc
    _ = ∑ a : ternaryPhaseSupport, ∑ b : Fin 3, (if a.val j = b then u a else 0) * g b := by
      apply Finset.sum_congr rfl
      intro a _
      simp [ite_mul]
    _ = ∑ b : Fin 3, (∑ a : ternaryPhaseSupport, if a.val j = b then u a else 0) * g b := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp_rw [u, ternaryPhaseProbability_uniform_role]

 
theorem ternaryRoleGaussianGram (j l : Fin 3) (k m : Fin 2) :
    ((ternaryRoleGaussianMatrix j)ᵀ * ternaryRoleGaussianMatrix l) k m =
      ∑ a : ternaryPhaseSupport,
        (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a} *
          (ternaryNoiseScore k.succ (a.val j) * ternaryNoiseScore m.succ (a.val l)) := by
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.transpose_apply]
  unfold ternaryRoleGaussianMatrix
  let v := (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a}
  have hv : 0 ≤ v := measureReal_nonneg
  have h : (Real.sqrt v)^2 = v := Real.sq_sqrt hv
  change (Real.sqrt v * _) * (Real.sqrt v * _) = v * _
  calc
    _ = (Real.sqrt v)^2 *
        (ternaryNoiseScore k.succ (a.val j) * ternaryNoiseScore m.succ (a.val l)) := by ring
    _ = _ := by rw [h]

theorem ternaryRoleGaussian_isometry (j : Fin 3) :
    (ternaryRoleGaussianMatrix j)ᵀ * ternaryRoleGaussianMatrix j = 1 := by
  classical
  ext k m
  rw [ternaryRoleGaussianGram, ternaryPhase_role_sum j
    (fun x => ternaryNoiseScore k.succ x * ternaryNoiseScore m.succ x),
    ternaryNoiseScore_orthogonal, Matrix.one_apply]
  by_cases hm : k=m
  · subst m
    simp
  · have hs : k.succ ≠ m.succ := fun h => hm (Fin.succ_injective _ h)
    simp [hm, hs]

theorem ternaryRoleGaussian_discrete_mean (j : Fin 3) (k : Fin 2) :
    ∑ a : ternaryPhaseSupport,
      (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a} *
        ternaryNoiseScore k.succ (a.val j) = 0 := by
  rw [ternaryPhase_role_sum]
  have h := ternaryNoiseScore_orthogonal k.succ 0
  have h0 (a : Fin 3) : ternaryNoiseScore 0 a = 1 := by simp [ternaryNoiseScore]
  simpa only [h0, mul_one, ite_eq_right (Fin.succ_ne_zero k)] using h

end Green17.PhaseHaar
end

-- Green17/GaussianRoleMarginal.lean
section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace
namespace Green17

noncomputable def matrixEuclideanMap {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] (M : Matrix B A ℝ) :
    EuclideanSpace ℝ A →L[ℝ] EuclideanSpace ℝ B :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

theorem matrixEuclideanMap_adjoint {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (M : Matrix B A ℝ) :
    (matrixEuclideanMap M).adjoint = matrixEuclideanMap Mᵀ := by
  unfold matrixEuclideanMap
  rw [← LinearMap.adjoint_toContinuousLinearMap, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.conjTranspose_eq_transpose_of_trivial M,
    Matrix.toLin_conjTranspose]

theorem matrixEuclideanMap_coisometry {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (M : Matrix B A ℝ)
    (hM : M*Mᵀ = 1) :
    (stdGaussian (EuclideanSpace ℝ A)).map (matrixEuclideanMap M) =
      stdGaussian (EuclideanSpace ℝ B) := by
  apply stdGaussian_map_coisometry
  intro t
  rw [matrixEuclideanMap_adjoint]
  change toLp 2 (M *ᵥ (Mᵀ *ᵥ t.ofLp)) = t
  rw [Matrix.mulVec_mulVec, hM, Matrix.one_mulVec, toLp_ofLp]

namespace PhaseHaar

 
theorem ternaryGaussian_role_marginal (j : Fin 3) :
    (stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)).map
      (matrixEuclideanMap (ternaryRoleGaussianMatrix j)ᵀ) =
        stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
  apply matrixEuclideanMap_coisometry
  rw [Matrix.transpose_transpose]
  exact ternaryRoleGaussian_isometry j

end PhaseHaar
end Green17
end

-- Green17/TernaryRoleRotation.lean
section
open Matrix MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17

noncomputable def ternaryRotation : Matrix (Fin 2) (Fin 2) ℝ :=
  rotationMatrix (ternaryScaleA * ternaryScaleB)

theorem ternaryRotation_offDiagonal_sq :
    (ternaryScaleA * ternaryScaleB)^2 = (3:ℝ)/4 := by
  have ha : ternaryScaleA^2 = 3/2 := Real.sq_sqrt (by norm_num)
  have hb : ternaryScaleB^2 = 1/2 := Real.sq_sqrt (by norm_num)
  rw [mul_pow,ha,hb]
  norm_num

theorem ternaryRotation_six : ternaryRotation ^ 6 = 1 :=
  rotationMatrix_six _ ternaryRotation_offDiagonal_sq

theorem ternaryRotation_transpose_eq_pow : ternaryRotationᵀ = ternaryRotation ^ 5 :=
  rotationMatrix_transpose_eq_pow _ ternaryRotation_offDiagonal_sq

theorem ternaryRotation_transpose_mul_self : ternaryRotationᵀ * ternaryRotation = 1 :=
  rotationMatrix_transpose_mul_self _ ternaryRotation_offDiagonal_sq

theorem ternaryNoiseScore_succ_eq_centered (k : Fin 2) (x : Fin 3) :
    ternaryNoiseScore k.succ x = centeredScore2 ternaryScaleA ternaryScaleB k x := by
  fin_cases k <;> fin_cases x <;> norm_num [ternaryNoiseScore,centeredScore2]

 
theorem ternaryRoleGaussianGram_rotation (j l : Fin 3) :
    (ternaryRoleGaussianMatrix j)ᵀ * ternaryRoleGaussianMatrix l =
      if j = l then 1 else (1/2 : ℝ) •
        (if l = j+1 then ternaryRotation else ternaryRotationᵀ) := by
  classical
  ext k m
  rw [ternaryRoleGaussianGram]
  simp only [ternaryPhaseProbability_atom,ternaryNoiseScore_succ_eq_centered]
  let w : Fin 2 → Fin 3 → ℝ := centeredScore2 ternaryScaleA ternaryScaleB
  change (∑ a : ternaryPhaseSupport, (1/6 : ℝ) *
      (w k (a.val j) * w m (a.val l))) = _
  have he : (∑ a : ternaryPhaseSupport, (1/6 : ℝ) *
      (w k (a.val j) * w m (a.val l))) =
      ∑ a : TernaryAtom, (1/6 : ℝ) * (w k (ternaryRole j a) * w m (ternaryRole l a)) :=
    Fintype.sum_equiv ternaryPhaseSupportEquiv.symm _ _ fun a => by
      have h (i : Fin 3) : ternaryRole i (ternaryPhaseSupportEquiv.symm a) = a.val i :=
        congrArg (fun t : ternaryPhaseSupport => t.val i)
          (ternaryPhaseSupportEquiv.apply_symm_apply a)
      rw [h j,h l]
  rw [he,Fintype.sum_prod_type]
  have hb : (∑ x : Fin 3, ∑ b : Bool, (1/6 : ℝ) *
      (w k (ternaryRole j (x,b)) * w m (ternaryRole l (x,b)))) =
      ∑ x : Fin 3, (1/6 : ℝ) *
        (w k x * w m x + w k (x+j) * w m (x+l)) := by
    apply Finset.sum_congr rfl
    intro x _
    simp only [Fintype.sum_bool,ternaryRole, Bool.false_eq_true,ite_false,ite_true,add_zero,mul_add]
    ring
  rw [hb]
  exact centeredScore2_role_gram ternaryScaleA ternaryScaleB
    (Real.sq_sqrt (by norm_num)) (Real.sq_sqrt (by norm_num)) j l k m

end Green17.PhaseHaar
end

-- Green17/GaussianRoleMoments.lean
section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace BigOperators
namespace Green17

theorem stdGaussian_linear_mean {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (a : E) :
    (∫ x, ⟪a,x⟫ ∂stdGaussian E) = 0 :=
  integral_strongDual_stdGaussian (innerSL ℝ a)

theorem stdGaussian_linear_second {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (a b : E) :
    (∫ x, ⟪a,x⟫*⟪b,x⟫ ∂stdGaussian E) = ⟪a,b⟫ := by
  have h := covarianceBilin_apply (μ := stdGaussian E) IsGaussian.memLp_two_id a b
  simp only [covarianceBilin_stdGaussian, id_eq, integral_id_stdGaussian] at h
  simp only [sub_zero] at h
  exact h.symm

 
theorem stdGaussian_finTwo_map_pair :
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).map
      (fun x => MeasurableEquiv.finTwoArrow x.ofLp) = gaussianPairMeasure := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  exact (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq

namespace PhaseHaar

noncomputable def ternaryGaussianScore (j : Fin 3) (k : Fin 2)
    (x : EuclideanSpace ℝ ternaryPhaseSupport) : ℝ :=
  (matrixEuclideanMap (ternaryRoleGaussianMatrix j)ᵀ x).ofLp k

theorem ternaryGaussianScore_eq_inner (j : Fin 3) (k : Fin 2)
    (x : EuclideanSpace ℝ ternaryPhaseSupport) :
    ternaryGaussianScore j k x =
      ⟪toLp 2 (fun a => ternaryRoleGaussianMatrix j a k), x⟫ := by
  change ((ternaryRoleGaussianMatrix j)ᵀ *ᵥ x.ofLp) k = _
  simp [Matrix.mulVec, dotProduct, PiLp.inner_apply, Real.inner_apply, mul_comm]

theorem ternaryGaussianScore_memLp (j : Fin 3) (k : Fin 2) :
    MemLp (ternaryGaussianScore j k) 2 (stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)) := by
  have h : ternaryGaussianScore j k = fun x => ⟪toLp 2 (fun a => ternaryRoleGaussianMatrix j a k), x⟫ :=
    funext (ternaryGaussianScore_eq_inner j k)
  rw [h]
  apply MemLp.continuousLinearMap_comp
    (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)))
    (innerSL ℝ (toLp 2 (fun a => ternaryRoleGaussianMatrix j a k)))

theorem ternaryGaussianScore_mean (j : Fin 3) (k : Fin 2) :
    (∫ x, ternaryGaussianScore j k x ∂stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)) = 0 := by
  simp_rw [ternaryGaussianScore_eq_inner]
  exact stdGaussian_linear_mean _

 
theorem ternaryGaussianScore_second (j l : Fin 3) (k m : Fin 2) :
    (∫ x, ternaryGaussianScore j k x * ternaryGaussianScore l m x
        ∂stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)) =
      ∑ a : ternaryPhaseSupport,
        (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a} *
          (ternaryNoiseScore k.succ (a.val j) * ternaryNoiseScore m.succ (a.val l)) := by
  simp_rw [ternaryGaussianScore_eq_inner]
  rw [stdGaussian_linear_second, ← ternaryRoleGaussianGram]
  simp [PiLp.inner_apply, Real.inner_apply, Matrix.mul_apply, mul_comm]

theorem ternaryGaussian_role_pair_marginal (j : Fin 3) :
    (stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)).map
      (fun x => MeasurableEquiv.finTwoArrow (matrixEuclideanMap (ternaryRoleGaussianMatrix j)ᵀ x).ofLp) =
        gaussianPairMeasure := by
  let f := matrixEuclideanMap (ternaryRoleGaussianMatrix j)ᵀ
  let g := fun x : EuclideanSpace ℝ (Fin 2) => MeasurableEquiv.finTwoArrow x.ofLp
  change (stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)).map (g ∘ f) = _
  rw [← Measure.map_map (by fun_prop : Measurable g) f.continuous.measurable]
  change ((stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)).map
    (matrixEuclideanMap (ternaryRoleGaussianMatrix j)ᵀ)).map g = _
  rw [ternaryGaussian_role_marginal]
  exact stdGaussian_finTwo_map_pair

end PhaseHaar
end Green17
end

-- Green17/TernaryRoleSiteLift.lean
section
open Matrix
open scoped BigOperators
namespace Green17.PhaseHaar

variable {S A B C : Type*} [DecidableEq S]

noncomputable def siteBlockLift (M : Matrix B A ℝ) : Matrix (S × B) (S × A) ℝ :=
  fun b a => if b.1 = a.1 then M b.2 a.2 else 0

theorem siteBlockLift_transpose (M : Matrix B A ℝ) :
    (siteBlockLift (S := S) M)ᵀ = siteBlockLift Mᵀ := by
  ext a b
  simp [siteBlockLift,eq_comm]

theorem siteBlockLift_one [DecidableEq A] : siteBlockLift (S := S) (1 : Matrix A A ℝ) = 1 := by
  ext b a
  rcases b with ⟨s,b⟩
  rcases a with ⟨t,a⟩
  by_cases h : s=t <;> simp [siteBlockLift,Matrix.one_apply,h]

theorem siteBlockLift_mul [Fintype S] [Fintype B] (M : Matrix C B ℝ) (N : Matrix B A ℝ) :
    siteBlockLift (S := S) (M*N) = siteBlockLift M * siteBlockLift N := by
  classical
  ext c a
  rcases c with ⟨s,c⟩
  rcases a with ⟨t,a⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  unfold siteBlockLift
  change (if s=t then (M*N) c a else 0) =
    ∑ r : S, ∑ b : B, (if s=r then M c b else 0) * (if r=t then N b a else 0)
  by_cases h : s=t
  · subst t
    rw [if_pos rfl,Matrix.mul_apply,Finset.sum_eq_single s]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : s=r
    · subst r
      simp [h]
    · simp [hr]

theorem siteBlockLift_smul (c : ℝ) (M : Matrix B A ℝ) :
    siteBlockLift (S := S) (c • M) = c • siteBlockLift M := by
  ext a b
  by_cases h : a.1=b.1 <;> simp [siteBlockLift,h]

theorem siteBlockLift_pow [Fintype S] [Fintype A] [DecidableEq A]
    (M : Matrix A A ℝ) (k : ℕ) :
    siteBlockLift (S := S) (M^k) = (siteBlockLift M)^k := by
  induction k with
  | zero => simpa only [pow_zero] using (siteBlockLift_one (S := S) (A := A))
  | succ k ih => rw [pow_succ,pow_succ,siteBlockLift_mul,ih]

noncomputable def ternaryRoleSite (S : Type*) [DecidableEq S] (j : Fin 3) :
    Matrix (S × ternaryPhaseSupport) (S × Fin 2) ℝ :=
  siteBlockLift (ternaryRoleGaussianMatrix j)

theorem ternaryRoleSite_isometry [Fintype S] (j : Fin 3) :
    (ternaryRoleSite S j)ᵀ * ternaryRoleSite S j = 1 := by
  unfold ternaryRoleSite
  rw [siteBlockLift_transpose,← siteBlockLift_mul,ternaryRoleGaussian_isometry,siteBlockLift_one]

theorem ternaryRoleSite_gram [Fintype S] (j l : Fin 3) :
    (ternaryRoleSite S j)ᵀ * ternaryRoleSite S l =
      if j=l then 1 else (1/2 : ℝ) •
        (if l=j+1 then siteBlockLift ternaryRotation else (siteBlockLift ternaryRotation)ᵀ) := by
  unfold ternaryRoleSite
  rw [siteBlockLift_transpose,← siteBlockLift_mul,ternaryRoleGaussianGram_rotation]
  by_cases h : j=l
  · simp [h,siteBlockLift_one]
  by_cases g : l=j+1
  · simp [h,g,siteBlockLift_smul]
  · simp [h,g,siteBlockLift_smul,siteBlockLift_transpose]

end Green17.PhaseHaar
end

-- Green17/JointHybridLaw.lean
section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17

abbrev JointHybridBlock : Bool → Type
  | false => ternaryPhaseSupport
  | true => EuclideanSpace ℝ ternaryPhaseSupport

instance jointHybridBlockMeasurable : (b : Bool) → MeasurableSpace (JointHybridBlock b)
  | false => inferInstanceAs (MeasurableSpace ternaryPhaseSupport)
  | true => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ ternaryPhaseSupport))

noncomputable def jointHybridBlockMeasure (b : Bool) : Measure (JointHybridBlock b) :=
  match b with
  | false => (ternaryPhaseProbability : Measure ternaryPhaseSupport)
  | true => stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)

instance jointHybridBlockProbability (b : Bool) : IsProbabilityMeasure (jointHybridBlockMeasure b) := by
  cases b
  · exact inferInstanceAs (IsProbabilityMeasure (ternaryPhaseProbability : Measure ternaryPhaseSupport))
  · exact inferInstanceAs (IsProbabilityMeasure (stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)))

noncomputable def jointHybridRole (b : Bool) (j : Fin 3) :
    JointHybridBlock b → RoleHybridSite b :=
  match b with
  | false => fun x => x.val j
  | true => fun x => MeasurableEquiv.finTwoArrow
    (matrixEuclideanMap (ternaryRoleGaussianMatrix j)ᵀ x).ofLp

theorem measurable_jointHybridRole (b : Bool) (j : Fin 3) : Measurable (jointHybridRole b j) := by
  cases b
  · exact measurable_of_finite _
  · change Measurable (fun x : EuclideanSpace ℝ ternaryPhaseSupport =>
      MeasurableEquiv.finTwoArrow (matrixEuclideanMap (ternaryRoleGaussianMatrix j)ᵀ x).ofLp)
    fun_prop

theorem ternaryRoleMeasure_atom (a : Fin 3) :
    ternaryRoleMeasure.real {a} = ternaryNoiseWeight a := by
  simp [ternaryRoleMeasure, Measure.real, ternaryNoiseWeight]

theorem ternaryPhase_role_marginal (j : Fin 3) :
    (ternaryPhaseProbability : Measure ternaryPhaseSupport).map (fun x => x.val j) =
      ternaryRoleMeasure := by
  apply MeasureTheory.ext_iff_measureReal_singleton.mpr
  intro a
  rw [ternaryRoleMeasure_atom, map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton _)]
  let s := Finset.univ.filter (fun x : ternaryPhaseSupport => x.val j = a)
  have hs : (s : Set ternaryPhaseSupport) = (fun x : ternaryPhaseSupport => x.val j) ⁻¹' {a} := by
    ext x
    simp [s]
  rw [← hs, ← sum_measureReal_singleton]
  simpa only [s, Finset.sum_filter] using ternaryPhaseProbability_uniform_role j a

theorem jointHybrid_role_marginal (b : Bool) (j : Fin 3) :
    (jointHybridBlockMeasure b).map (jointHybridRole b j) = roleHybridSiteMeasure b := by
  cases b
  · exact ternaryPhase_role_marginal j
  · exact ternaryGaussian_role_pair_marginal j

 
theorem jointHybrid_role_row_marginal {n : ℕ} (b : Fin n → Bool) (j : Fin 3) :
    (Measure.pi (fun i => jointHybridBlockMeasure (b i))).map
      (fun x i => jointHybridRole (b i) j (x i)) =
        Measure.pi (fun i => roleHybridSiteMeasure (b i)) := by
  rw [Measure.pi_map_pi (fun i => (measurable_jointHybridRole (b i) j).aemeasurable)]
  simp_rw [jointHybrid_role_marginal]

theorem measurePreserving_jointHybridRoleRow {n : ℕ} (b : Fin n → Bool) (j : Fin 3) :
    MeasurePreserving (fun x i => jointHybridRole (b i) j (x i))
      (Measure.pi (fun i => jointHybridBlockMeasure (b i)))
      (Measure.pi (fun i => roleHybridSiteMeasure (b i))) := by
  refine ⟨Measurable.of_eval (fun i => (measurable_jointHybridRole (b i) j).comp
    (measurable_pi_apply i)), jointHybrid_role_row_marginal b j⟩

end Green17.PhaseHaar
end

-- Green17/JointHybridInfluence.lean
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17

variable {n : ℕ}

noncomputable def hybridRowPolynomial (b : Fin n → Bool) (c : (Fin n → Fin 3) → ℝ)
    (x : (i : Fin n) → RoleHybridSite (b i)) : ℝ :=
  ∑ k, c k * ∏ i, roleHybridSiteMode (b i) (k i) (x i)

noncomputable def jointHybridPolynomial (b : Fin n → Bool) (j : Fin 3)
    (c : (Fin n → Fin 3) → ℝ) (x : (i : Fin n) → JointHybridBlock (b i)) : ℝ :=
  hybridRowPolynomial b c (fun i => jointHybridRole (b i) j (x i))

noncomputable def jointHybridLaw (b : Fin n → Bool) :
    Measure ((i : Fin n) → JointHybridBlock (b i)) :=
  Measure.pi (fun i => jointHybridBlockMeasure (b i))

instance (b : Fin n → Bool) : IsProbabilityMeasure (jointHybridLaw b) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i => jointHybridBlockMeasure (b i))))

theorem jointHybridPolynomial_pow_integral (b : Fin n → Bool) (j : Fin 3)
    (c : (Fin n → Fin 3) → ℝ) (p : ℕ) :
    (∫ x, (jointHybridPolynomial b j c x)^p ∂jointHybridLaw b) =
      ∫ x, (hybridRowPolynomial b c x)^p ∂Measure.pi (fun i => roleHybridSiteMeasure (b i)) := by
  let m := measurePreserving_jointHybridRoleRow b j
  let f : (i : Fin n) → JointHybridBlock (b i) → RoleHybridSite (b i) :=
    fun i => jointHybridRole (b i) j
  let g := fun x => (hybridRowPolynomial b c x)^p
  have hg : Integrable g (Measure.pi (fun i => roleHybridSiteMeasure (b i))) :=
    roleHybridMode_integrable_pow b c p
  have hm := hg.aestronglyMeasurable
  rw [← m.map_eq] at hm
  exact (integral_map m.measurable.aemeasurable hm).symm.trans (congrArg (integral · g) m.map_eq)

theorem jointHybridPolynomial_integrable_pow (b : Fin n → Bool) (j : Fin 3)
    (c : (Fin n → Fin 3) → ℝ) (p : ℕ) :
    Integrable (fun x => (jointHybridPolynomial b j c x)^p) (jointHybridLaw b) := by
  let m := measurePreserving_jointHybridRoleRow b j
  have h : Integrable (fun x => (hybridRowPolynomial b c x)^p)
      (Measure.pi (fun i => roleHybridSiteMeasure (b i))) := roleHybridMode_integrable_pow b c p
  rw [← m.map_eq] at h
  exact h.comp_measurable m.measurable

theorem jointHybridPolynomial_second (b : Fin n → Bool) (j : Fin 3)
    (c : (Fin n → Fin 3) → ℝ) :
    (∫ x, (jointHybridPolynomial b j c x)^2 ∂jointHybridLaw b) = ∑ k, (c k)^2 := by
  rw [jointHybridPolynomial_pow_integral]
  exact roleHybridMode_second b c

theorem jointHybridPolynomial_fourth (b : Fin n → Bool) (j : Fin 3)
    (c : (Fin n → Fin 3) → ℝ) (d : ℕ) (hc : ∀ k, d < varyingDegree k → c k = 0) :
    (∫ x, (jointHybridPolynomial b j c x)^4 ∂jointHybridLaw b) ≤
      ((36:ℝ)^(2*d) * ∑ k, (c k)^2)^2 := by
  rw [jointHybridPolynomial_pow_integral]
  exact roleHybridMode_fourth b d c hc

 
theorem jointHybridPolynomial_active_third (b : Fin n → Bool) (j : Fin 3)
    (c : (Fin n → Fin 3) → ℝ) (i : Fin n) (d : ℕ) (hc : ∀ k, d < varyingDegree k → c k = 0) :
    (∫ x, |jointHybridPolynomial b j (activeModeCoeffs c i) x|^3 ∂jointHybridLaw b) ≤
      (36:ℝ)^(2*d) * (modeInfluence c i * Real.sqrt (modeInfluence c i)) := by
  let v := jointHybridPolynomial b j (activeModeCoeffs c i)
  have hi₁ : Integrable v (jointHybridLaw b) := by
    simpa only [pow_one, v] using jointHybridPolynomial_integrable_pow b j (activeModeCoeffs c i) 1
  have hi₂ : Integrable (fun x => (v x)^2) (jointHybridLaw b) :=
    jointHybridPolynomial_integrable_pow b j (activeModeCoeffs c i) 2
  have hi₄ : Integrable (fun x => (v x)^4) (jointHybridLaw b) :=
    jointHybridPolynomial_integrable_pow b j (activeModeCoeffs c i) 4
  have hm₁ : MemLp (fun x => |v x|) 2 (jointHybridLaw b) :=
    (memLp_two_iff_integrable_sq hi₁.abs.aestronglyMeasurable).2 (by simpa only [sq_abs] using hi₂)
  have hm₂ : MemLp (fun x => (v x)^2) 2 (jointHybridLaw b) :=
    (memLp_two_iff_integrable_sq hi₂.aestronglyMeasurable).2
      (by simpa only [← pow_mul, Nat.reduceMul] using hi₄)
  have h₂ := jointHybridPolynomial_second b j (activeModeCoeffs c i)
  have h₄ := jointHybridPolynomial_fourth b j (activeModeCoeffs c i) d
    (activeModeCoeffs_degree c i d hc)
  rw [activeModeCoeffs_energy] at h₂ h₄
  refine integral_third_le_influence v (by simpa using hm₁) (by simpa using hm₂)
    (by positivity) (modeInfluence_nonneg c i) h₂.le ?_
  simpa only [mul_pow] using h₄

end Green17.PhaseHaar
end

-- Green17/JointSiteReplacement.lean
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace Green17.PhaseHaar
open Green17

abbrev PhaseScoreIndex := Fin 3 × Fin 2

noncomputable def jointSiteScore (b : Bool) (e : PhaseScoreIndex)
    (x : JointHybridBlock b) : ℝ :=
  roleHybridSiteMode b (e.2.succ) (jointHybridRole b e.1 x)

theorem jointSiteScore_true (e : PhaseScoreIndex) (x : JointHybridBlock true) :
    jointSiteScore true e x = ternaryGaussianScore e.1 e.2 x := by
  rcases e with ⟨j,k⟩
  fin_cases k <;>
    simp [jointSiteScore, roleHybridSiteMode, jointHybridRole, gaussianPairMode,
      ternaryGaussianScore, MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo,
      piFinTwoEquiv]

theorem jointSiteScore_memLp (b : Bool) (e : PhaseScoreIndex) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (jointSiteScore b e) p (jointHybridBlockMeasure b) := by
  cases b
  · letI := jointHybridBlockProbability false
    have hm : Measurable (jointSiteScore false e) := measurable_of_finite _
    refine MemLp.of_bound hm.aestronglyMeasurable (∑ x, ‖jointSiteScore false e x‖) ?_
    exact Filter.Eventually.of_forall fun x =>
      Finset.single_le_sum (fun y _ => norm_nonneg (jointSiteScore false e y)) (Finset.mem_univ x)
  · have hh : jointSiteScore true e =
        fun x => ⟪WithLp.toLp 2 (fun a => ternaryRoleGaussianMatrix e.1 a e.2),x⟫ :=
      funext (fun x => (jointSiteScore_true e x).trans (ternaryGaussianScore_eq_inner _ _ _))
    rw [hh]
    exact MemLp.continuousLinearMap_comp
      (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)) p hp)
      (innerSL ℝ (WithLp.toLp 2 (fun a => ternaryRoleGaussianMatrix e.1 a e.2)))

theorem jointSiteScore_mean (b : Bool) (e : PhaseScoreIndex) :
    (∫ x, jointSiteScore b e x ∂jointHybridBlockMeasure b) = 0 := by
  cases b
  · change (∫ x : ternaryPhaseSupport, ternaryNoiseScore e.2.succ (x.val e.1)
        ∂(ternaryPhaseProbability : Measure ternaryPhaseSupport)) = _
    rw [integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul]
    exact ternaryRoleGaussian_discrete_mean e.1 e.2
  · simp_rw [jointSiteScore_true]
    exact ternaryGaussianScore_mean e.1 e.2

theorem jointSiteScore_second_match (e f : PhaseScoreIndex) :
    (∫ x, jointSiteScore false e x * jointSiteScore false f x ∂jointHybridBlockMeasure false) =
      ∫ x, jointSiteScore true e x * jointSiteScore true f x ∂jointHybridBlockMeasure true := by
  change (∫ x : ternaryPhaseSupport,
      ternaryNoiseScore e.2.succ (x.val e.1) * ternaryNoiseScore f.2.succ (x.val f.1)
      ∂(ternaryPhaseProbability : Measure ternaryPhaseSupport)) = _
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul, jointSiteScore_true]
  exact (ternaryGaussianScore_second e.1 f.1 e.2 f.2).symm

noncomputable def jointSiteLinear (b : Bool) (a : PhaseScoreIndex → ℝ)
    (x : JointHybridBlock b) : ℝ := ∑ e, a e * jointSiteScore b e x

theorem jointSiteLinear_memLp (b : Bool) (a : PhaseScoreIndex → ℝ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (jointSiteLinear b a) p (jointHybridBlockMeasure b) := by
  have h := memLp_finsetSum' Finset.univ
    (fun e _ => (jointSiteScore_memLp b e p hp).const_mul (a e))
  have he : (∑ e : PhaseScoreIndex, fun x : JointHybridBlock b => a e * jointSiteScore b e x) =
    jointSiteLinear b a := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [← he]
  exact h

theorem jointSiteLinear_moments (a : PhaseScoreIndex → ℝ) :
    ((∫ x, jointSiteLinear false a x ∂jointHybridBlockMeasure false) =
      ∫ x, jointSiteLinear true a x ∂jointHybridBlockMeasure true) ∧
    ((∫ x, (jointSiteLinear false a x)^2 ∂jointHybridBlockMeasure false) =
      ∫ x, (jointSiteLinear true a x)^2 ∂jointHybridBlockMeasure true) := by
  apply linear_score_moments_match
  · intro e
    exact memLp_one_iff_integrable.1 (jointSiteScore_memLp false e 1 (by simp))
  · intro e
    exact memLp_one_iff_integrable.1 (jointSiteScore_memLp true e 1 (by simp))
  · intro e f
    exact (jointSiteScore_memLp false e 2 (by simp)).integrable_mul (jointSiteScore_memLp false f 2 (by simp))
  · intro e f
    exact (jointSiteScore_memLp true e 2 (by simp)).integrable_mul (jointSiteScore_memLp true f 2 (by simp))
  · intro e
    rw [jointSiteScore_mean, jointSiteScore_mean]
  · exact jointSiteScore_second_match

 
theorem jointSite_phase_replace (A : ℝ) (a : PhaseScoreIndex → ℝ) :
    ‖(∫ x, smoothPhase 1 (A + jointSiteLinear false a x) ∂jointHybridBlockMeasure false) -
      ∫ x, smoothPhase 1 (A + jointSiteLinear true a x) ∂jointHybridBlockMeasure true‖ ≤
      4 * ((∫ x, |jointSiteLinear false a x|^3 ∂jointHybridBlockMeasure false) +
      ∫ x, |jointSiteLinear true a x|^3 ∂jointHybridBlockMeasure true) := by
  letI := jointHybridBlockProbability false
  letI := jointHybridBlockProbability true
  obtain ⟨h₁,h₂⟩ := jointSiteLinear_moments a
  apply scalar_hybrid_replacement A _ _ _ _ _ _ _ _ h₁ h₂
  · exact memLp_one_iff_integrable.1 (jointSiteLinear_memLp false a 1 (by simp))
  · exact memLp_one_iff_integrable.1 (jointSiteLinear_memLp true a 1 (by simp))
  · exact (jointSiteLinear_memLp false a 2 (by simp)).integrable_sq
  · exact (jointSiteLinear_memLp true a 2 (by simp)).integrable_sq
  · simpa only [Real.norm_eq_abs] using (jointSiteLinear_memLp false a 3 (by simp)).integrable_norm_pow'
  · simpa only [Real.norm_eq_abs] using (jointSiteLinear_memLp true a 3 (by simp)).integrable_norm_pow'

end Green17.PhaseHaar
end

-- Green17/JointHybridThirdSum.lean
section
open MeasureTheory
open scoped BigOperators
namespace Green17

theorem abs_three_sum_cube_le (a b c : ℝ) :
    |a+b+c|^3 ≤ 27*(|a|^3+|b|^3+|c|^3) := by
  let m := max |a| (max |b| |c|)
  have ha : |a| ≤ m := le_max_left _ _
  have hb : |b| ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hc : |c| ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hu : |a+b+c| ≤ 3*m := by
    refine (abs_add_le (a+b) c).trans ?_
    linarith [abs_add_le a b]
  have hm : m^3 ≤ |a|^3+|b|^3+|c|^3 := by
    dsimp [m]
    by_cases h : |a| ≤ max |b| |c|
    · rw [max_eq_right h]
      by_cases hbc : |b| ≤ |c|
      · rw [max_eq_right hbc]
        linarith [show 0 ≤ |a|^3 by positivity, show 0 ≤ |b|^3 by positivity]
      · rw [max_eq_left (le_of_not_ge hbc)]
        linarith [show 0 ≤ |a|^3 by positivity, show 0 ≤ |c|^3 by positivity]
    · rw [max_eq_left (le_of_not_ge h)]
      linarith [show 0 ≤ |b|^3 by positivity, show 0 ≤ |c|^3 by positivity]
  calc
    _ ≤ (3*m)^3 := pow_le_pow_left₀ (abs_nonneg _) hu 3
    _ = 27*m^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by norm_num)

theorem integral_abs_three_sum_cube_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a b c : X → ℝ) (hm : AEStronglyMeasurable (fun x => |a x+b x+c x|^3) μ)
    (ha : Integrable (fun x => |a x|^3) μ)
    (hb : Integrable (fun x => |b x|^3) μ)
    (hc : Integrable (fun x => |c x|^3) μ) :
    (∫ x, |a x+b x+c x|^3 ∂μ) ≤
      27*((∫ x, |a x|^3 ∂μ)+(∫ x, |b x|^3 ∂μ)+(∫ x, |c x|^3 ∂μ)) := by
  have hdom : ∀ᵐ x ∂μ, ‖|a x+b x+c x|^3‖ ≤ 27*(|a x|^3+|b x|^3+|c x|^3) := by
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact abs_three_sum_cube_le _ _ _
  have hsum := ((ha.add hb).add hc).const_mul 27
  have ht := hsum.mono' hm hdom
  calc
    _ ≤ ∫ x, 27*(|a x|^3+|b x|^3+|c x|^3) ∂μ :=
      integral_mono_ae ht hsum (Filter.Eventually.of_forall fun x => abs_three_sum_cube_le _ _ _)
    _ = _ := by
      rw [integral_const_mul]
      exact congrArg (fun t : ℝ => 27*t) <| (integral_add (ha.add hb) hc).trans <|
        congrArg (fun t : ℝ => t + ∫ x, |c x|^3 ∂μ) (integral_add ha hb)

namespace PhaseHaar

theorem jointHybrid_active_sum_third {n : ℕ} (b : Fin n → Bool)
    (c : Fin 3 → (Fin n → Fin 3) → ℝ) (i : Fin n) (d : ℕ)
    (hc : ∀ j k, d < varyingDegree k → c j k = 0) :
    (∫ x, |∑ j, jointHybridPolynomial b j (activeModeCoeffs (c j) i) x|^3 ∂jointHybridLaw b) ≤
      (27*36^(2*d):ℝ) * ∑ j, modeInfluence (c j) i * Real.sqrt (modeInfluence (c j) i) := by
  let v := fun j : Fin 3 => jointHybridPolynomial b j (activeModeCoeffs (c j) i)
  have hi (j : Fin 3) : Integrable (v j) (jointHybridLaw b) := by
    simpa only [pow_one, v] using jointHybridPolynomial_integrable_pow b j
      (activeModeCoeffs (c j) i) 1
  have hi₃ (j : Fin 3) : Integrable (fun x => |v j x|^3) (jointHybridLaw b) := by
    simpa only [Real.norm_eq_abs, ← abs_pow, v] using
      (jointHybridPolynomial_integrable_pow b j (activeModeCoeffs (c j) i) 3).norm
  have hm : AEStronglyMeasurable (fun x => |v 0 x+v 1 x+v 2 x|^3) (jointHybridLaw b) :=
    (((hi 0).add (hi 1)).add (hi 2)).abs.aestronglyMeasurable.pow 3
  have hv := integral_abs_three_sum_cube_le (v 0) (v 1) (v 2) hm (hi₃ 0) (hi₃ 1) (hi₃ 2)
  simp only [Fin.sum_univ_three]
  refine hv.trans ?_
  have he (j : Fin 3) := jointHybridPolynomial_active_third b j (c j) i d (hc j)
  nlinarith only [he 0, he 1, he 2]

theorem jointHybrid_active_sum_third_integrable {n : ℕ} (b : Fin n → Bool)
    (c : Fin 3 → (Fin n → Fin 3) → ℝ) (i : Fin n) :
    Integrable (fun x => |∑ j, jointHybridPolynomial b j (activeModeCoeffs (c j) i) x|^3)
      (jointHybridLaw b) := by
  let v := fun j : Fin 3 => jointHybridPolynomial b j (activeModeCoeffs (c j) i)
  have hi (j : Fin 3) : Integrable (v j) (jointHybridLaw b) := by
    simpa only [pow_one, v] using jointHybridPolynomial_integrable_pow b j
      (activeModeCoeffs (c j) i) 1
  have hi₃ (j : Fin 3) : Integrable (fun x => |v j x|^3) (jointHybridLaw b) := by
    simpa only [Real.norm_eq_abs, ← abs_pow, v] using
      (jointHybridPolynomial_integrable_pow b j (activeModeCoeffs (c j) i) 3).norm
  have hm : AEStronglyMeasurable (fun x => |v 0 x + v 1 x + v 2 x|^3) (jointHybridLaw b) :=
    (((hi 0).add (hi 1)).add (hi 2)).abs.aestronglyMeasurable.pow 3
  have hsum := (((hi₃ 0).add (hi₃ 1)).add (hi₃ 2)).const_mul 27
  have hh := hsum.mono' hm (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact abs_three_sum_cube_le (v 0 x) (v 1 x) (v 2 x))
  simpa only [Fin.sum_univ_three, v] using hh

end PhaseHaar
end Green17
end

-- Green17/JointSiteProductReplacement.lean
section
open MeasureTheory
namespace Green17.PhaseHaar
open Green17

 
theorem jointSite_phase_replace_product {Z : Type*} [MeasurableSpace Z]
    (ρ : Measure Z) [SFinite ρ] (A : Z → ℝ) (a : Z → PhaseScoreIndex → ℝ)
    (hl : Integrable (fun zx : Z × JointHybridBlock false =>
      smoothPhase 1 (A zx.1 + jointSiteLinear false (a zx.1) zx.2))
      (ρ.prod (jointHybridBlockMeasure false)))
    (hr : Integrable (fun zx : Z × JointHybridBlock true =>
      smoothPhase 1 (A zx.1 + jointSiteLinear true (a zx.1) zx.2))
      (ρ.prod (jointHybridBlockMeasure true)))
    (htl : Integrable (fun zx : Z × JointHybridBlock false =>
      |jointSiteLinear false (a zx.1) zx.2|^3) (ρ.prod (jointHybridBlockMeasure false)))
    (htr : Integrable (fun zx : Z × JointHybridBlock true =>
      |jointSiteLinear true (a zx.1) zx.2|^3) (ρ.prod (jointHybridBlockMeasure true))) :
    ‖(∫ zx : Z × JointHybridBlock false,
        smoothPhase 1 (A zx.1 + jointSiteLinear false (a zx.1) zx.2)
        ∂ρ.prod (jointHybridBlockMeasure false)) -
      ∫ zx : Z × JointHybridBlock true,
        smoothPhase 1 (A zx.1 + jointSiteLinear true (a zx.1) zx.2)
        ∂ρ.prod (jointHybridBlockMeasure true)‖ ≤
      4 * ((∫ zx : Z × JointHybridBlock false, |jointSiteLinear false (a zx.1) zx.2|^3
        ∂ρ.prod (jointHybridBlockMeasure false)) +
        ∫ zx : Z × JointHybridBlock true, |jointSiteLinear true (a zx.1) zx.2|^3
        ∂ρ.prod (jointHybridBlockMeasure true)) := by
  letI := jointHybridBlockProbability false
  letI := jointHybridBlockProbability true
  rw [integral_prod _ hl, integral_prod _ hr, integral_prod _ htl, integral_prod _ htr]
  let L := fun z => ∫ x, smoothPhase 1 (A z + jointSiteLinear false (a z) x)
    ∂jointHybridBlockMeasure false
  let R := fun z => ∫ x, smoothPhase 1 (A z + jointSiteLinear true (a z) x)
    ∂jointHybridBlockMeasure true
  let UL := fun z => ∫ x, |jointSiteLinear false (a z) x|^3 ∂jointHybridBlockMeasure false
  let UR := fun z => ∫ x, |jointSiteLinear true (a z) x|^3 ∂jointHybridBlockMeasure true
  have hL : Integrable L ρ := hl.integral_prod_left
  have hR : Integrable R ρ := hr.integral_prod_left
  have hUL : Integrable UL ρ := htl.integral_prod_left
  have hUR : Integrable UR ρ := htr.integral_prod_left
  change ‖(∫ z, L z ∂ρ) - ∫ z, R z ∂ρ‖ ≤ 4 * ((∫ z, UL z ∂ρ) + ∫ z, UR z ∂ρ)
  rw [← integral_sub hL hR, ← integral_add hUL hUR, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hL.sub hR).norm ((hUL.add hUR).const_mul 4)
      (Filter.Eventually.of_forall fun z => jointSite_phase_replace (A z) (a z)))

end Green17.PhaseHaar
end

-- Green17/PhaseHybridBlockSplit.lean
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17

variable {n : ℕ}

noncomputable def siteSliceCoefficient
    (b : Fin (n+1) → Bool) (j : Fin 3) (c : (Fin (n+1) → Fin 3) → ℝ)
    (i : Fin (n+1)) (k : Fin 3) (z : ∀ t : Fin n, JointHybridBlock (b (i.succAbove t))) : ℝ :=
  ∑ w : Fin n → Fin 3, c (Fin.insertNth i k w) *
    ∏ t, roleHybridSiteMode (b (i.succAbove t)) (w t) (jointHybridRole (b (i.succAbove t)) j (z t))

theorem roleHybridSiteMode_zero (b : Bool) (x : RoleHybridSite b) :
    roleHybridSiteMode b 0 x = 1 := by
  cases b
  · change ternaryNoiseScore 0 x = 1
    simp [ternaryNoiseScore]
  · change gaussianPairMode 0 x = 1
    norm_num [gaussianPairMode]

 
theorem jointHybridPolynomial_split_site
    (b : Fin (n+1) → Bool) (j : Fin 3) (c : (Fin (n+1) → Fin 3) → ℝ)
    (i : Fin (n+1)) (x : ∀ t, JointHybridBlock (b t)) :
    jointHybridPolynomial b j c x =
      siteSliceCoefficient b j c i 0 (fun t => x (i.succAbove t)) +
        ∑ k : Fin 2, siteSliceCoefficient b j c i k.succ (fun t => x (i.succAbove t)) *
          jointSiteScore (b i) (j,k) (x i) := by
  classical
  let g := fun w : Fin (n+1) → Fin 3 =>
    c w * ∏ t, roleHybridSiteMode (b t) (w t) (jointHybridRole (b t) j (x t))
  change (∑ w, g w) = _
  let e := Fin.insertNthEquiv (fun _ : Fin (n+1) => Fin 3) i
  rw [← (Fintype.sum_equiv e (fun w => g (e w)) g (fun _ => rfl)),
    Fintype.sum_prod_type]
  have hh (k : Fin 3) :
      (∑ w : Fin n → Fin 3, g (e (k,w))) =
      siteSliceCoefficient b j c i k (fun t => x (i.succAbove t)) *
        roleHybridSiteMode (b i) k (jointHybridRole (b i) j (x i)) := by
    unfold siteSliceCoefficient
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w _
    change c (Fin.insertNth i k w) * (∏ t,
      roleHybridSiteMode (b t) (Fin.insertNth (α := fun _ => Fin 3) i k w t) (jointHybridRole (b t) j (x t))) = _
    rw [Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    ring
  simp_rw [hh]
  rw [Fin.sum_univ_succ]
  rw [roleHybridSiteMode_zero, mul_one]
  rfl

 
theorem jointHybrid_sum_split_site
    (b : Fin (n+1) → Bool) (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ)
    (i : Fin (n+1)) (x : ∀ t, JointHybridBlock (b t)) :
    (∑ j, jointHybridPolynomial b j (c j) x) =
      (∑ j, siteSliceCoefficient b j (c j) i 0 (fun t => x (i.succAbove t))) +
        jointSiteLinear (b i)
          (fun e => siteSliceCoefficient b e.1 (c e.1) i e.2.succ (fun t => x (i.succAbove t)))
          (x i) := by
  calc
    _ = ∑ j, (siteSliceCoefficient b j (c j) i 0 (fun t => x (i.succAbove t)) +
        ∑ k : Fin 2, siteSliceCoefficient b j (c j) i k.succ (fun t => x (i.succAbove t)) *
          jointSiteScore (b i) (j,k) (x i)) :=
      Finset.sum_congr rfl (fun j _ => jointHybridPolynomial_split_site b j (c j) i x)
    _ = _ := by rw [Finset.sum_add_distrib, jointSiteLinear, Fintype.sum_prod_type]

theorem siteSliceCoefficient_active
    (b : Fin (n+1) → Bool) (j : Fin 3) (c : (Fin (n+1) → Fin 3) → ℝ)
    (i : Fin (n+1)) (k : Fin 3) (z : ∀ t : Fin n, JointHybridBlock (b (i.succAbove t))) :
    siteSliceCoefficient b j (activeModeCoeffs c i) i k z =
      if k = 0 then 0 else siteSliceCoefficient b j c i k z := by
  by_cases hk : k = 0 <;> simp [siteSliceCoefficient, activeModeCoeffs, hk]

theorem jointHybrid_active_sum_is_site_linear
    (b : Fin (n+1) → Bool) (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ)
    (i : Fin (n+1)) (x : ∀ t, JointHybridBlock (b t)) :
    (∑ j, jointHybridPolynomial b j (activeModeCoeffs (c j) i) x) =
      jointSiteLinear (b i)
        (fun e => siteSliceCoefficient b e.1 (c e.1) i e.2.succ (fun t => x (i.succAbove t)))
        (x i) := by
  rw [jointHybrid_sum_split_site]
  have hzero : (∑ j, siteSliceCoefficient b j (activeModeCoeffs (c j) i) i 0
      (fun t => x (i.succAbove t))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [siteSliceCoefficient_active, if_pos rfl]
  have htail : (fun e : PhaseScoreIndex => siteSliceCoefficient b e.1
      (activeModeCoeffs (c e.1) i) i e.2.succ (fun t => x (i.succAbove t))) =
        fun e => siteSliceCoefficient b e.1 (c e.1) i e.2.succ (fun t => x (i.succAbove t)) := by
    funext e
    rw [siteSliceCoefficient_active, if_neg (Fin.succ_ne_zero _)]
  rw [hzero, htail, zero_add]

end Green17.PhaseHaar
end

-- Green17/PhaseHybridSeparateSite.lean
section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17

variable {n : ℕ}

abbrev JointHybridRest (b : Fin (n+1) → Bool) (i : Fin (n+1)) :=
  ∀ t : Fin n, JointHybridBlock (b (i.succAbove t))

noncomputable def jointHybridRestLaw (b : Fin (n+1) → Bool) (i : Fin (n+1)) :
    Measure (JointHybridRest b i) :=
  Measure.pi (fun t => jointHybridBlockMeasure (b (i.succAbove t)))

instance jointHybridRestLawProbability (b : Fin (n+1) → Bool) (i : Fin (n+1)) :
    IsProbabilityMeasure (jointHybridRestLaw b i) :=
  inferInstanceAs (IsProbabilityMeasure
    (Measure.pi (fun t => jointHybridBlockMeasure (b (i.succAbove t)))))

def jointHybridSeparateSite (b : Fin (n+1) → Bool) (i : Fin (n+1)) :
    ((t : Fin (n+1)) → JointHybridBlock (b t)) ≃ᵐ
      JointHybridRest b i × JointHybridBlock (b i) :=
  (MeasurableEquiv.piFinSuccAbove (fun t => JointHybridBlock (b t)) i).trans
    MeasurableEquiv.prodComm

@[simp] theorem jointHybridSeparateSite_apply (b : Fin (n+1) → Bool) (i : Fin (n+1))
    (x : (t : Fin (n+1)) → JointHybridBlock (b t)) :
    jointHybridSeparateSite b i x = ((fun t => x (i.succAbove t)), x i) := rfl

theorem jointHybridSeparateSite_measurePreserving (b : Fin (n+1) → Bool) (i : Fin (n+1)) :
    MeasurePreserving (jointHybridSeparateSite b i)
      (jointHybridLaw b) ((jointHybridRestLaw b i).prod (jointHybridBlockMeasure (b i))) := by
  exact Measure.measurePreserving_swap.comp
    (measurePreserving_piFinSuccAbove (fun t => jointHybridBlockMeasure (b t)) i)

set_option maxHeartbeats 1000000 in
theorem jointHybrid_site_linear_integrable (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (i : Fin (n+1)) :
    Integrable (fun zx : JointHybridRest b i × JointHybridBlock (b i) =>
      |jointSiteLinear (b i) (fun e => siteSliceCoefficient b e.1 (c e.1) i e.2.succ zx.1) zx.2|^3)
      ((jointHybridRestLaw b i).prod (jointHybridBlockMeasure (b i))) := by
  let e := jointHybridSeparateSite b i
  let g := fun zx : JointHybridRest b i × JointHybridBlock (b i) =>
    |jointSiteLinear (b i) (fun k => siteSliceCoefficient b k.1 (c k.1) i k.2.succ zx.1) zx.2|^3
  have hv := jointHybrid_active_sum_third_integrable b c i
  have hcomp : Integrable (g ∘ e) (jointHybridLaw b) := by
    apply hv.congr
    filter_upwards with x
    change |∑ j, jointHybridPolynomial b j (activeModeCoeffs (c j) i) x|^3 =
      |jointSiteLinear (b i)
        (fun k => siteSliceCoefficient b k.1 (c k.1) i k.2.succ (fun t => x (i.succAbove t)))
        (x i)|^3
    rw [jointHybrid_active_sum_is_site_linear]
  exact ((jointHybridSeparateSite_measurePreserving b i).integrable_comp_emb
    e.measurableEmbedding).1 hcomp

noncomputable def jointHybridTestPhase (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (x : ∀ t, JointHybridBlock (b t)) : ℂ :=
  smoothPhase 1 (∑ j, jointHybridPolynomial b j (c j) x)

noncomputable def jointHybridSitePhase (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (i : Fin (n+1))
    (zx : JointHybridRest b i × JointHybridBlock (b i)) : ℂ :=
  smoothPhase 1 ((∑ j, siteSliceCoefficient b j (c j) i 0 zx.1) +
    jointSiteLinear (b i) (fun e => siteSliceCoefficient b e.1 (c e.1) i e.2.succ zx.1) zx.2)

theorem jointHybridTestPhase_eq_site (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (i : Fin (n+1))
    (x : ∀ t, JointHybridBlock (b t)) :
    jointHybridTestPhase b c x = jointHybridSitePhase b c i (jointHybridSeparateSite b i x) := by
  rw [jointHybridTestPhase, jointHybridSitePhase, jointHybridSeparateSite_apply,
    jointHybrid_sum_split_site]

theorem jointHybridTestPhase_integrable (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) :
    Integrable (jointHybridTestPhase b c) (jointHybridLaw b) := by
  have hi (j : Fin 3) : Integrable (jointHybridPolynomial b j (c j)) (jointHybridLaw b) := by
    simpa only [pow_one] using jointHybridPolynomial_integrable_pow b j (c j) 1
  have hsum : Integrable (fun x => ∑ j, jointHybridPolynomial b j (c j) x) (jointHybridLaw b) :=
    integrable_finsetSum _ (fun j _ => hi j)
  have hcont : Continuous (smoothPhase 1) := by unfold smoothPhase; fun_prop
  exact Integrable.of_bound (hcont.comp_aestronglyMeasurable hsum.aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun x => (smoothPhase_norm _ _).le)

theorem jointHybridSitePhase_integrable (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (i : Fin (n+1)) :
    Integrable (jointHybridSitePhase b c i)
      ((jointHybridRestLaw b i).prod (jointHybridBlockMeasure (b i))) := by
  let e := jointHybridSeparateSite b i
  apply ((jointHybridSeparateSite_measurePreserving b i).integrable_comp_emb
    e.measurableEmbedding).1
  exact (jointHybridTestPhase_integrable b c).congr
    (Filter.Eventually.of_forall fun x => jointHybridTestPhase_eq_site b c i x)

theorem jointHybridTestPhase_integral_eq_site (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (i : Fin (n+1)) :
    (∫ x, jointHybridTestPhase b c x ∂jointHybridLaw b) =
      ∫ zx, jointHybridSitePhase b c i zx ∂(jointHybridRestLaw b i).prod
        (jointHybridBlockMeasure (b i)) := by
  calc
    _ = ∫ x, jointHybridSitePhase b c i (jointHybridSeparateSite b i x) ∂jointHybridLaw b :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => jointHybridTestPhase_eq_site b c i x)
    _ = _ := (jointHybridSeparateSite_measurePreserving b i).integral_comp'
      (jointHybridSitePhase b c i)

theorem jointHybrid_active_third_integral_eq_site (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (i : Fin (n+1)) :
    (∫ x, |∑ j, jointHybridPolynomial b j (activeModeCoeffs (c j) i) x|^3 ∂jointHybridLaw b) =
      ∫ zx : JointHybridRest b i × JointHybridBlock (b i),
        |jointSiteLinear (b i) (fun e => siteSliceCoefficient b e.1 (c e.1) i e.2.succ zx.1) zx.2|^3
        ∂(jointHybridRestLaw b i).prod (jointHybridBlockMeasure (b i)) := by
  let g := fun zx : JointHybridRest b i × JointHybridBlock (b i) =>
    |jointSiteLinear (b i) (fun e => siteSliceCoefficient b e.1 (c e.1) i e.2.succ zx.1) zx.2|^3
  calc
    _ = ∫ x, g (jointHybridSeparateSite b i x) ∂jointHybridLaw b := by
      apply integral_congr_ae
      filter_upwards with x
      rw [jointHybrid_active_sum_is_site_linear]
      rfl
    _ = _ := (jointHybridSeparateSite_measurePreserving b i).integral_comp' g

end Green17.PhaseHaar
end

-- Green17/PhaseHybridHeadReplace.lean
section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17

variable {n : ℕ}

def headHybridFlags (b : Bool) (r : Fin n → Bool) : Fin (n+1) → Bool :=
  Fin.cons b r

noncomputable def jointHybridPhaseValue (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) : ℂ :=
  ∫ x, jointHybridTestPhase b c x ∂jointHybridLaw b

 
theorem jointHybrid_replace_head (r : Fin n → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (d : ℕ)
    (hc : ∀ j k, d < varyingDegree k → c j k = 0) :
    ‖jointHybridPhaseValue (headHybridFlags false r) c -
      jointHybridPhaseValue (headHybridFlags true r) c‖ ≤
      (216*36^(2*d):ℝ) *
        ∑ j, modeInfluence (c j) 0 * Real.sqrt (modeInfluence (c j) 0) := by
  let L := headHybridFlags false r
  let R := headHybridFlags true r
  let A := fun z : JointHybridRest L 0 => ∑ j, siteSliceCoefficient L j (c j) 0 0 z
  let a := fun z : JointHybridRest L 0 => fun e : PhaseScoreIndex =>
    siteSliceCoefficient L e.1 (c e.1) 0 e.2.succ z
  have h := jointSite_phase_replace_product (jointHybridRestLaw L 0) A a
    (jointHybridSitePhase_integrable L c 0) (jointHybridSitePhase_integrable R c 0)
    (jointHybrid_site_linear_integrable L c 0) (jointHybrid_site_linear_integrable R c 0)
  have h₁ := jointHybrid_active_third_integral_eq_site L c 0
  have h₂ := jointHybrid_active_third_integral_eq_site R c 0
  have hv₁ := jointHybrid_active_sum_third L c 0 d hc
  have hv₂ := jointHybrid_active_sum_third R c 0 d hc
  change ‖jointHybridPhaseValue L c - jointHybridPhaseValue R c‖ ≤ _
  rw [jointHybridPhaseValue, jointHybridPhaseValue, jointHybridTestPhase_integral_eq_site L c 0,
    jointHybridTestPhase_integral_eq_site R c 0]
  refine h.trans ?_
  rw [h₁] at hv₁
  rw [h₂] at hv₂
  let S : ℝ := ∑ j, modeInfluence (c j) 0 * Real.sqrt (modeInfluence (c j) 0)
  let C : ℝ := 27*36^(2*d)
  have hvL : (∫ zx : JointHybridRest L 0 × JointHybridBlock false,
    |jointSiteLinear false (a zx.1) zx.2|^3
      ∂(jointHybridRestLaw L 0).prod (jointHybridBlockMeasure false)) ≤ C*S := hv₁
  have hvR : (∫ zx : JointHybridRest L 0 × JointHybridBlock true,
    |jointSiteLinear true (a zx.1) zx.2|^3
      ∂(jointHybridRestLaw L 0).prod (jointHybridBlockMeasure true)) ≤ C*S := hv₂
  calc
    _ ≤ 4*(C*S + C*S) := mul_le_mul_of_nonneg_left (add_le_add hvL hvR) (by norm_num)
    _ = _ := by dsimp [C,S]; ring

end Green17.PhaseHaar
end

-- Green17/PhaseHybridReindex.lean
section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17

variable {n : ℕ}

def reindexPhaseCoefficients {m : ℕ} (τ : Equiv.Perm (Fin m))
    (c : (Fin m → Fin 3) → ℝ) (k : Fin m → Fin 3) : ℝ :=
  c (k ∘ τ.symm)

theorem varyingDegree_phasePerm {m : ℕ} (τ : Equiv.Perm (Fin m)) (k : Fin m → Fin 3) :
    varyingDegree (k ∘ τ) = varyingDegree k := by
  simp only [varyingDegree, Finset.card_eq_sum_ones, Finset.sum_filter, Function.comp_apply]
  exact Fintype.sum_equiv τ _ _ (fun _ => rfl)

theorem modeInfluence_phasePerm {m : ℕ} (τ : Equiv.Perm (Fin m))
    (c : (Fin m → Fin 3) → ℝ) (i : Fin m) :
    modeInfluence (reindexPhaseCoefficients τ c) i = modeInfluence c (τ i) := by
  classical
  unfold modeInfluence
  apply Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl (Fin 3))) _ _
  intro k
  simp [reindexPhaseCoefficients, Function.comp_apply, Equiv.arrowCongr]

theorem jointHybridPolynomial_phasePerm {m : ℕ}
    (b : Fin m → Bool) (τ : Equiv.Perm (Fin m)) (j : Fin 3)
    (c : (Fin m → Fin 3) → ℝ) (x : ∀ i, JointHybridBlock (b (τ i))) :
    jointHybridPolynomial (b ∘ τ) j (reindexPhaseCoefficients τ c) x =
      jointHybridPolynomial b j c
        (MeasurableEquiv.piCongrLeft (fun i => JointHybridBlock (b i)) τ x) := by
  classical
  unfold jointHybridPolynomial hybridRowPolynomial
  let e := MeasurableEquiv.piCongrLeft (fun i => JointHybridBlock (b i)) τ
  apply Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl (Fin 3))) _ _
  intro k
  change c (k ∘ τ.symm) * (∏ i, roleHybridSiteMode (b (τ i)) (k i)
      (jointHybridRole (b (τ i)) j (x i))) =
    c (k ∘ τ.symm) * (∏ i, roleHybridSiteMode (b i) ((k ∘ τ.symm) i)
      (jointHybridRole (b i) j (e x i)))
  congr 1
  apply Fintype.prod_equiv τ _ _
  intro i
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  change roleHybridSiteMode (b (τ i)) (k i) (jointHybridRole (b (τ i)) j (x i)) =
    roleHybridSiteMode (b (τ i)) (k i) (jointHybridRole (b (τ i)) j (e x (τ i)))
  have hE : e x (τ i) = x i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun t => JointHybridBlock (b t)) τ x i
  exact congrArg (fun y => roleHybridSiteMode (b (τ i)) (k i)
    (jointHybridRole (b (τ i)) j y)) hE.symm

theorem jointHybridPhaseValue_phasePerm (b : Fin (n+1) → Bool)
    (τ : Equiv.Perm (Fin (n+1))) (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) :
    jointHybridPhaseValue (b ∘ τ) (fun j => reindexPhaseCoefficients τ (c j)) =
      jointHybridPhaseValue b c := by
  let e := MeasurableEquiv.piCongrLeft (fun i => JointHybridBlock (b i)) τ
  have h : MeasurePreserving e (jointHybridLaw (b ∘ τ)) (jointHybridLaw b) :=
    measurePreserving_piCongrLeft (fun i => jointHybridBlockMeasure (b i)) τ
  unfold jointHybridPhaseValue
  calc
    _ = ∫ x, jointHybridTestPhase b c (e x) ∂jointHybridLaw (b ∘ τ) := by
      apply integral_congr_ae
      filter_upwards with x
      unfold jointHybridTestPhase
      congr 1
      exact Finset.sum_congr rfl (fun j _ => jointHybridPolynomial_phasePerm b τ j (c j) x)
    _ = _ := h.integral_comp' _

end Green17.PhaseHaar
end
