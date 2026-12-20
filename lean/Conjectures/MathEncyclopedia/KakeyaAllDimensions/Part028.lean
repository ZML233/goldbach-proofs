import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part019
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part020
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part021

noncomputable section WrapFile0338
noncomputable section

namespace OAI.OLinearAlgebra.Moore

open Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def outerVariation {n : ℕ} (v w : Fin n → Quaternion ℝ) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  vecMulVec w (star v) + vecMulVec v (star w)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem outerVariation_isHermitian {n : ℕ} (v w : Fin n → Quaternion ℝ) :
    (outerVariation v w).IsHermitian := by
  change (outerVariation v w)ᴴ = outerVariation v w
  simp only [outerVariation, Matrix.conjTranspose_add, Matrix.conjTranspose_vecMulVec,
    star_star, add_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_outer {n : ℕ} (v w : Fin n → Quaternion ℝ) :
    HasDerivAt (fun s : ℝ ↦ OAI.Analysis.Calculus.Quaternion.outer (v + s • w)) (outerVariation v w) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hi : HasDerivAt (fun s : ℝ ↦ v i + s • w i) (w i) 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (w i)).const_add (v i) using 1
    simp
  have hj : HasDerivAt (fun s : ℝ ↦ v j + s • w j) (w j) 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (w j)).const_add (v j) using 1
    simp
  have hstar := quaternionStarCLM.hasFDerivAt.comp_hasDerivAt 0 hj
  change HasDerivAt (fun s : ℝ ↦ star (v j + s • w j)) (star (w j)) 0 at hstar
  have hprod := hi.mul hstar
  change HasDerivAt (fun s : ℝ ↦ (v i + s • w i) * star (v j + s • w j))
    (w i * star (v j + 0 • w j) + (v i + 0 • w i) * star (w j)) 0 at hprod
  simpa only [OAI.Analysis.Calculus.Quaternion.outer, outerVariation, Matrix.add_apply, vecMulVec_apply, Pi.star_apply,
    zero_smul, add_zero, Pi.add_apply, Pi.smul_apply] using hprod

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def mooreDifferentialCLM (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →L[ℝ] ℝ :=
  (mooreDifferentialLinear n A).toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_outerVariation_update {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v w : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreDifferential n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) (outerVariation v w) =
      mooreDifferential n A (outerVariation v w) := by
  by_cases ht : t = 0
  · simp [ht]
  have hL : HasDerivAt (fun s : ℝ ↦ mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer (v + s • w)))
      (mooreDifferential n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) (t • outerVariation v w)) 0 := by
    let F : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun s ↦ A + t • OAI.Analysis.Calculus.Quaternion.outer (v + s • w)
    have hentry (i j : Fin n) : HasDerivAt (fun s ↦ F s i j) ((t • outerVariation v w) i j) 0 := by
      have ho := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_outer v w) i) j
      change HasDerivAt (fun s ↦ A i j + t • OAI.Analysis.Calculus.Quaternion.outer (v + s • w) i j)
        (t • outerVariation v w i j) 0
      exact (ho.const_smul t).const_add (A i j)
    simpa only [F, zero_smul, add_zero] using
      hasDerivAt_mooreDet_path n F (t • outerVariation v w) 0 hentry
  have hR := (((mooreDifferentialCLM n A).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_outer v w)).const_mul t).const_add (mooreDet n A)
  change HasDerivAt (fun s : ℝ ↦ mooreDet n A + t * mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer (v + s • w)))
    (t * mooreDifferential n A (outerVariation v w)) 0 at hR
  have heq : (fun s : ℝ ↦ mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer (v + s • w))) =
      (fun s : ℝ ↦ mooreDet n A + t * mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer (v + s • w))) := by
    funext s
    exact mooreDet_add_outer_differential A (v + s • w) t
  rw [heq] at hL
  have he := hL.unique hR
  rw [mooreDifferential_smul] at he
  exact mul_left_cancel₀ ht he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realTrace_mul_vecMulVec {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v w : Fin n → Quaternion ℝ) :
    realTrace (C * vecMulVec v (star w)) = (star w ⬝ᵥ C *ᵥ v).re := by
  rw [Matrix.mul_vecMulVec]
  change (∑ i, (C *ᵥ v) i * star (w i)).re = (∑ i, star (w i) * (C *ᵥ v) i).re
  simp only [quaternion_re_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ quaternion_re_mul_comm _ _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hermitian_dotProduct_real_swap {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : C.IsHermitian)
    (v w : Fin n → Quaternion ℝ) :
    (star v ⬝ᵥ C *ᵥ w).re = (star w ⬝ᵥ C *ᵥ v).re := by
  have hCe : Cᴴ = C := hC
  have hs : star (star w ⬝ᵥ C *ᵥ v) = star v ⬝ᵥ C *ᵥ w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_dotProduct_star, Matrix.star_vecMul,
      star_star, hCe]
  rw [← hs]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realTrace_mul_outerVariation {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : C.IsHermitian)
    (v w : Fin n → Quaternion ℝ) :
    realTrace (C * outerVariation v w) = 2 * (star w ⬝ᵥ C *ᵥ v).re := by
  rw [outerVariation, Matrix.mul_add, realTrace_add, realTrace_mul_vecMulVec,
    realTrace_mul_vecMulVec, hermitian_dotProduct_real_swap C hC v w]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreCofactor_outer_mulVec {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) *ᵥ v = mooreCofactor n A *ᵥ v := by
  let C := mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) - mooreCofactor n A
  have hC : C.IsHermitian :=
    (mooreCofactor_isHermitian n _).sub (mooreCofactor_isHermitian n _)
  have hzero (w : Fin n → Quaternion ℝ) : 2 * (star w ⬝ᵥ C *ᵥ v).re = 0 := by
    rw [← realTrace_mul_outerVariation C hC v w]
    dsimp only [C]
    rw [Matrix.sub_mul, realTrace_sub,
      mooreCofactor_pairing n _ _ (outerVariation_isHermitian v w),
      mooreCofactor_pairing n _ _ (outerVariation_isHermitian v w),
      mooreDifferential_outerVariation_update, sub_self]
  have hz : C *ᵥ v = 0 := by
    by_contra hn
    have hI : (complexify (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ))).PosDef := by
      rw [complexify_one]
      exact Matrix.PosDef.one
    have hp := (complexify_posDef_iff isHermitian_one).mp hI (C *ᵥ v) hn
    rw [quaternionForm_eq_dotProduct, Matrix.one_mulVec] at hp
    linarith [hzero (C *ᵥ v)]
  exact sub_eq_zero.mp (by simpa only [C, Matrix.sub_mulVec] using hz)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreCofactor_outer_vecMul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    star v ᵥ* mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) = star v ᵥ* mooreCofactor n A := by
  have h := congrArg star (mooreCofactor_outer_mulVec A v t)
  have hC₀ : (mooreCofactor n A)ᴴ = mooreCofactor n A := mooreCofactor_isHermitian n A
  have hC₁ : (mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v))ᴴ = mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) :=
    mooreCofactor_isHermitian n _
  simpa only [Matrix.star_mulVec, hC₀, hC₁] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fixedVecMulLinear {n : ℕ} (v : Fin n → Quaternion ℝ) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →ₗ[ℝ] (Fin n → Quaternion ℝ) where
  toFun A := v ᵥ* A
  map_add' A B := by
    funext j
    simp [Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    funext j
    simp [Matrix.vecMul, dotProduct, Finset.smul_sum]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fixedVecMulCLM {n : ℕ} (v : Fin n → Quaternion ℝ) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →L[ℝ] (Fin n → Quaternion ℝ) :=
  (fixedVecMulLinear v).toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreCofactor_fderiv_outer_vecMul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) :
    star v ᵥ* (fderiv ℝ (mooreCofactor n) A (OAI.Analysis.Calculus.Quaternion.outer v)) = 0 := by
  have hcurve : HasDerivAt (fun s : ℝ ↦ A + s • OAI.Analysis.Calculus.Quaternion.outer v) (OAI.Analysis.Calculus.Quaternion.outer v) 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (OAI.Analysis.Calculus.Quaternion.outer v)).const_add A using 1
    simp
  have hC := ((contDiff_mooreCofactor n 1).differentiable (by simp)) A
  have hC' : HasFDerivAt (mooreCofactor n) (fderiv ℝ (mooreCofactor n) A)
      (A + (0 : ℝ) • OAI.Analysis.Calculus.Quaternion.outer v) := by
    simpa only [zero_smul, add_zero] using! hC.hasFDerivAt
  have hd : HasDerivAt (fun s : ℝ ↦ mooreCofactor n (A + s • OAI.Analysis.Calculus.Quaternion.outer v))
      (fderiv ℝ (mooreCofactor n) A (OAI.Analysis.Calculus.Quaternion.outer v)) 0 := by
    simpa only [zero_smul, add_zero, Function.comp_def] using!
      hC'.comp_hasDerivAt 0 hcurve
  have hl := (fixedVecMulCLM (star v)).hasFDerivAt.comp_hasDerivAt 0 hd
  change HasDerivAt (fun s : ℝ ↦ star v ᵥ* mooreCofactor n (A + s • OAI.Analysis.Calculus.Quaternion.outer v))
    (star v ᵥ* (fderiv ℝ (mooreCofactor n) A (OAI.Analysis.Calculus.Quaternion.outer v))) 0 at hl
  have hc : HasDerivAt (fun s : ℝ ↦ star v ᵥ* mooreCofactor n (A + s • OAI.Analysis.Calculus.Quaternion.outer v)) 0 0 := by
    simpa only [mooreCofactor_outer_vecMul] using
      hasDerivAt_const (0 : ℝ) (star v ᵥ* mooreCofactor n A)
  exact hl.unique hc

end OAI.OLinearAlgebra.Moore
end
end WrapFile0338

noncomputable section WrapFile0317
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open scoped Matrix Matrix.Norms.Elementwise

variable {E m s : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype m] [Fintype s] [DecidableEq m] [DecidableEq s]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def directionalRealHessian (d : m × s → E) (f : E → ℝ) (x : E) :
    Matrix (m × s) (m × s) ℝ :=
  fun p q => fderiv ℝ (fderiv ℝ f) x (d p) (d q)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def directionalHessian (e : s → Q) (d : m × s → E) (f : E → ℝ) (x : E) :
    Matrix m m Q := hessianMap e (directionalRealHessian d f x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def directionalThirdTensor (d : m × s → E) (f : E → ℝ) (x : E)
    (p : m × s) : Matrix (m × s) (m × s) ℝ :=
  fun q r => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (d p) (d q) (d r)

omit [DecidableEq m] [DecidableEq s] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_directionalRealHessian (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    HasFDerivAt (directionalRealHessian d f)
      (ContinuousLinearMap.pi fun q => ContinuousLinearMap.pi fun r =>
        ((fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x).flip (d q)).flip (d r)) x := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  apply hasFDerivAt_pi.mpr
  intro q
  apply hasFDerivAt_pi.mpr
  intro r
  simpa [directionalRealHessian] using!
    (hH.hasFDerivAt.clm_apply (hasFDerivAt_const (d q) x)).clm_apply
      (hasFDerivAt_const (d r) x)

omit [DecidableEq m] [DecidableEq s] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_directionalRealHessian (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) (p : m × s) :
    fderiv ℝ (directionalRealHessian d f) x (d p) = directionalThirdTensor d f x p := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he (q r : m × s) :=
    (hH.clm_apply (differentiableAt_const (d q))).clm_apply (differentiableAt_const (d r))
  change (fderiv ℝ (fun y q r => fderiv ℝ (fderiv ℝ f) y (d q) (d r)) x (d p) :
      (m × s) → (m × s) → ℝ) =
    fun q r => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (d p) (d q) (d r)
  rw [fderiv_pi (fun q => differentiableAt_pi.mpr (he q))]
  ext q r
  simp only [ContinuousLinearMap.pi_apply]
  rw [fderiv_pi (he q)]
  exact fderiv_second_apply hf _ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def hessianCLM (e : s → Q) :
    Matrix (m × s) (m × s) ℝ →L[ℝ] Matrix m m Q :=
  (hessianLinearMap e).toContinuousLinearMap

omit [DecidableEq m] [DecidableEq s] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_directionalHessian (e : s → Q) (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    HasFDerivAt (directionalHessian e d f)
      ((hessianCLM e).comp (fderiv ℝ (directionalRealHessian d f) x)) x := by
  simpa only using! (hessianCLM e).hasFDerivAt.comp x
    (hasFDerivAt_directionalRealHessian d hf).differentiableAt.hasFDerivAt

omit [DecidableEq m] [DecidableEq s] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_directionalHessian (e : s → Q) (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) (p : m × s) :
    fderiv ℝ (directionalHessian e d f) x (d p) =
      hessianMap e (directionalThirdTensor d f x p) := by
  have hF : fderiv ℝ (directionalHessian e d f) x =
      (hessianCLM e).comp (fderiv ℝ (directionalRealHessian d f) x) := by
    simpa only using! (hasFDerivAt_directionalHessian e d hf).fderiv
  rw [hF]
  change hessianMap e (fderiv ℝ (directionalRealHessian d f) x (d p)) = _
  rw [fderiv_directionalRealHessian d hf]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem directionalHessian_conservation (e : s → Q) (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x)
    (C : Matrix m m Q → Matrix m m Q)
    (hC : DifferentiableAt ℝ C (directionalHessian e d f x))
    (hnull : ∀ g : m → Q,
      star g ᵥ* (fderiv ℝ C (directionalHessian e d f x) (outer g)) = 0) (b : m) :
    strongDivergence e
      (fun p => fderiv ℝ (fun y => C (directionalHessian e d f y)) x (d p)) b = 0 := by
  have hd (p : m × s) :
      fderiv ℝ (fun y => C (directionalHessian e d f y)) x (d p) =
        fderiv ℝ C (directionalHessian e d f x)
          (hessianMap e (directionalThirdTensor d f x p)) := by
    have hF : fderiv ℝ (fun y => C (directionalHessian e d f y)) x =
        (fderiv ℝ C (directionalHessian e d f x)).comp
          (fderiv ℝ (directionalHessian e d f) x) := by
      simpa only [Function.comp_def] using!
        fderiv_comp x hC (hasFDerivAt_directionalHessian e d hf).differentiableAt
    rw [hF]
    simp only [ContinuousLinearMap.comp_apply, fderiv_directionalHessian e d hf]
  simp only [hd]
  apply hessian_cofactor_symbol_zero e (fderiv ℝ C (directionalHessian e d f x)).toLinearMap
    hnull (directionalThirdTensor d f x)
  · intro p q r
    exact thirdDerivative_swap12 hf _ _ _
  · intro p q r
    exact thirdDerivative_swap23 hf _ _ _

end OAI.Analysis.Calculus.Quaternion
end
end WrapFile0317

noncomputable section WrapFile0339
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreCofactor_directionalHessian_divergence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]
    (e : s → Q) (d : Fin n × s → E) {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 3 f x) (b : Fin n) :
    strongDivergence e
      (fun p => fderiv ℝ (fun y => OAI.OLinearAlgebra.Moore.mooreCofactor n (directionalHessian e d f y)) x (d p))
      b = 0 := by
  apply directionalHessian_conservation e d hf (OAI.OLinearAlgebra.Moore.mooreCofactor n)
  · exact (OAI.OLinearAlgebra.Moore.contDiff_mooreCofactor n 1).differentiable (by norm_num) _
  · intro g
    exact OAI.OLinearAlgebra.Moore.mooreCofactor_fderiv_outer_vecMul _ g

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreCofactor_quaternionHessian_divergence
    {n s : ℕ} (e : Fin s → Q) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s} (hf : ContDiffAt ℝ 3 f x) (b : Fin n) :
    strongDivergence e
      (fun p => fderiv ℝ (fun y => OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f y)) x
        (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0 :=
  mooreCofactor_directionalHessian_divergence e OAI.Analysis.PDE.Dirichlet.coordinateVector hf b

end OAI.Analysis.Calculus.Quaternion
end
end WrapFile0339

noncomputable section WrapFile0340
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open OAI.OLinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder ContDiff

variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def matrixToFin (A : Matrix ι ι Q) : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) Q :=
  fun i j => A ((Fintype.equivFin ι).symm i) ((Fintype.equivFin ι).symm j)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def matrixFromFin (A : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) Q) : Matrix ι ι Q :=
  fun i j => A (Fintype.equivFin ι i) (Fintype.equivFin ι j)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def vectorToFin (v : ι → Q) : Fin (Fintype.card ι) → Q :=
  fun i => v ((Fintype.equivFin ι).symm i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def vectorFromFin (v : Fin (Fintype.card ι) → Q) : ι → Q :=
  fun i => v (Fintype.equivFin ι i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem vectorToFin_fromFin (v : Fin (Fintype.card ι) → Q) :
    vectorToFin (vectorFromFin (ι := ι) v) = v := by
  funext i
  simp [vectorToFin, vectorFromFin]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def matrixToFinCLM : Matrix ι ι Q →L[ℝ]
    Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) Q :=
  ({ toFun := matrixToFin
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Matrix ι ι Q →ₗ[ℝ] _).toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def matrixFromFinCLM : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) Q →L[ℝ]
    Matrix ι ι Q :=
  ({ toFun := matrixFromFin
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : _ →ₗ[ℝ] Matrix ι ι Q).toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem matrixToFin_fromFin (A : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) Q) :
    matrixToFin (matrixFromFin (ι := ι) A) = A := by
  apply Matrix.ext
  intro i j
  simp [matrixToFin, matrixFromFin]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem vectorToFin_injective : Function.Injective (vectorToFin (ι := ι)) := by
  intro u v h
  funext i
  simpa [vectorToFin] using congrFun h (Fintype.equivFin ι i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem matrixToFin_mulVec (A : Matrix ι ι Q) (v : ι → Q) :
    matrixToFin A *ᵥ vectorToFin v = vectorToFin (A *ᵥ v) := by
  funext i
  simp only [matrixToFin, vectorToFin, Matrix.mulVec, dotProduct]
  exact (Fintype.equivFin ι).symm.sum_comp
    (fun j => A ((Fintype.equivFin ι).symm i) j * v j)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem star_vecMul_matrixFromFin (v : ι → Q)
    (A : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) Q) :
    star v ᵥ* matrixFromFin A =
      fun b => (star (vectorToFin v) ᵥ* A) (Fintype.equivFin ι b) := by
  funext b
  simp only [Matrix.vecMul, dotProduct, Pi.star_apply, matrixFromFin, vectorToFin]
  simpa only [Equiv.symm_apply_apply] using (Fintype.equivFin ι).sum_comp
    (fun i => star (v ((Fintype.equivFin ι).symm i)) * A i (Fintype.equivFin ι b))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionForm_matrixToFin (A : Matrix ι ι Q) (v : ι → Q) :
    OAI.Analysis.PDE.Dirichlet.quaternionForm (matrixToFin A) (vectorToFin v) =
      star v ⬝ᵥ (A *ᵥ v) := by
  rw [OAI.OLinearAlgebra.Moore.quaternionForm_eq_dotProduct, matrixToFin_mulVec]
  exact (Fintype.equivFin ι).symm.sum_comp
    (fun i => star (v i) * (A *ᵥ v) i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_matrixToFin_posSemidef (A : Matrix ι ι Q)
    (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosSemidef) : (OAI.OLinearAlgebra.Moore.complexify (matrixToFin A)).PosSemidef :=
  hA.submatrix (fun i : Fin (Fintype.card ι) × Fin 2 =>
    ((Fintype.equivFin ι).symm i.1, i.2))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexed_complexify_posSemidef_iff (A : Matrix ι ι Q) (hA : A.IsHermitian) :
    (OAI.OLinearAlgebra.Moore.complexify A).PosSemidef ↔ ∀ v, 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re := by
  constructor
  · intro h v
    have hh := (OAI.OLinearAlgebra.Moore.complexify_posSemidef_iff
      (hA.submatrix (Fintype.equivFin ι).symm)).mp
        (complexify_matrixToFin_posSemidef A h) (vectorToFin v)
    change 0 ≤ (OAI.Analysis.PDE.Dirichlet.quaternionForm (matrixToFin A) (vectorToFin v)).re at hh
    simpa only [quaternionForm_matrixToFin] using hh
  · intro h
    have hh : (OAI.OLinearAlgebra.Moore.complexify (matrixToFin A)).PosSemidef := by
      apply (OAI.OLinearAlgebra.Moore.complexify_posSemidef_iff (hA.submatrix (Fintype.equivFin ι).symm)).mpr
      intro v
      have hv := h (vectorFromFin v)
      rw [← quaternionForm_matrixToFin, vectorToFin_fromFin] at hv
      exact hv
    have hback := hh.submatrix (fun i : ι × Fin 2 => (Fintype.equivFin ι i.1, i.2))
    simpa only [Matrix.submatrix, OAI.OLinearAlgebra.Moore.complexify, matrixToFin, Equiv.symm_apply_apply] using! hback

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def indexedMooreDet (A : Matrix ι ι Q) : ℝ := OAI.OLinearAlgebra.Moore.mooreDet (Fintype.card ι) (matrixToFin A)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def indexedCofactor (A : Matrix ι ι Q) : Matrix ι ι Q :=
  matrixFromFin (OAI.OLinearAlgebra.Moore.mooreCofactor (Fintype.card ι) (matrixToFin A))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexedCofactor_isHermitian (A : Matrix ι ι Q) : (indexedCofactor A).IsHermitian := by
  exact (OAI.OLinearAlgebra.Moore.mooreCofactor_isHermitian (Fintype.card ι) (matrixToFin A)).submatrix
    (Fintype.equivFin ι)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexedCofactor_posSemidef (A : Matrix ι ι Q) (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosSemidef) :
    (OAI.OLinearAlgebra.Moore.complexify (indexedCofactor A)).PosSemidef := by
  have hFin : (OAI.OLinearAlgebra.Moore.complexify (matrixToFin A)).PosSemidef :=
    hA.submatrix (fun i : Fin (Fintype.card ι) × Fin 2 =>
      ((Fintype.equivFin ι).symm i.1, i.2))
  exact (OAI.OLinearAlgebra.Moore.mooreCofactor_posSemidef _ hFin).submatrix
    (fun i : ι × Fin 2 => (Fintype.equivFin ι i.1, i.2))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_indexedCofactor (k : ℕ∞ω) : ContDiff ℝ k (indexedCofactor (ι := ι)) := by
  change ContDiff ℝ k ((matrixFromFinCLM (ι := ι)) ∘
    (OAI.OLinearAlgebra.Moore.mooreCofactor (Fintype.card ι)) ∘ (matrixToFinCLM (ι := ι)))
  exact (matrixFromFinCLM (ι := ι)).contDiff.comp
    ((OAI.OLinearAlgebra.Moore.contDiff_mooreCofactor (Fintype.card ι) k).comp (matrixToFinCLM (ι := ι)).contDiff)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_indexedCofactor (A : Matrix ι ι Q) :
    HasFDerivAt indexedCofactor
      (matrixFromFinCLM.comp
        ((fderiv ℝ (OAI.OLinearAlgebra.Moore.mooreCofactor (Fintype.card ι)) (matrixToFin A)).comp matrixToFinCLM)) A := by
  have hC := ((OAI.OLinearAlgebra.Moore.contDiff_mooreCofactor (Fintype.card ι) 1).differentiable (by simp))
    (matrixToFin A)
  simpa only using! matrixFromFinCLM.hasFDerivAt.comp A
    (hC.hasFDerivAt.comp A matrixToFinCLM.hasFDerivAt)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_indexedCofactor (A B : Matrix ι ι Q) :
    fderiv ℝ indexedCofactor A B =
      matrixFromFin (fderiv ℝ (OAI.OLinearAlgebra.Moore.mooreCofactor (Fintype.card ι)) (matrixToFin A) (matrixToFin B)) := by
  have hF : fderiv ℝ indexedCofactor A = matrixFromFinCLM.comp
      ((fderiv ℝ (OAI.OLinearAlgebra.Moore.mooreCofactor (Fintype.card ι)) (matrixToFin A)).comp matrixToFinCLM) := by
    simpa only using! (hasFDerivAt_indexedCofactor A).fderiv
  rw [hF]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexedCofactor_fderiv_outer_vecMul (A : Matrix ι ι Q) (v : ι → Q) :
    star v ᵥ* fderiv ℝ indexedCofactor A (outer v) = 0 := by
  rw [fderiv_indexedCofactor, star_vecMul_matrixFromFin]
  have hout : matrixToFin (outer v) = outer (vectorToFin v) := rfl
  rw [hout, OAI.OLinearAlgebra.Moore.mooreCofactor_fderiv_outer_vecMul]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexedCofactor_directionalHessian_divergence
    [DecidableEq ι]
    {E s : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype s] [DecidableEq s] (e : s → Q) (d : ι × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) (b : ι) :
    strongDivergence e
      (fun p => fderiv ℝ (fun y => indexedCofactor (directionalHessian e d f y)) x (d p)) b = 0 := by
  apply directionalHessian_conservation e d hf indexedCofactor
  · exact (contDiff_indexedCofactor 1).differentiable (by simp) _
  · intro v
    exact indexedCofactor_fderiv_outer_vecMul _ v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexedMooreDet_zero_of_kernel (A : Matrix ι ι Q) (hA : A.IsHermitian)
    (v : ι → Q) (hv : v ≠ 0) (hAv : A *ᵥ v = 0) : indexedMooreDet A = 0 := by
  apply OAI.OLinearAlgebra.Moore.mooreDet_zero_of_kernel (Fintype.card ι) (matrixToFin A)
    (hA.submatrix (Fintype.equivFin ι).symm) (vectorToFin v)
  · rw [matrixToFin_mulVec, hAv]
    rfl
  · intro hz
    apply hv
    apply vectorToFin_injective
    change vectorToFin v = 0
    exact hz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexedCofactor_image_in_kernel (A : Matrix ι ι Q) (hA : A.IsHermitian)
    (hdet : indexedMooreDet A = 0) (v : ι → Q) :
    A *ᵥ (indexedCofactor A *ᵥ v) = 0 := by
  apply vectorToFin_injective
  rw [← matrixToFin_mulVec, ← matrixToFin_mulVec]
  rw [indexedCofactor, matrixToFin_fromFin]
  exact OAI.OLinearAlgebra.Moore.mooreCofactor_image_in_kernel (matrixToFin A)
    (hA.submatrix (Fintype.equivFin ι).symm) hdet (vectorToFin v)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexedCofactor_diag_pos (A : Matrix ι ι Q) (k : ι)
    (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosSemidef) (hdet : indexedMooreDet A = 0)
    (hT : ∀ v ≠ 0, v k = 0 → 0 < (star v ⬝ᵥ (A *ᵥ v)).re) :
    0 < (indexedCofactor A k k).re := by
  apply OAI.OLinearAlgebra.Moore.mooreCofactor_diag_pos_of_tangential_pos (matrixToFin A) (Fintype.equivFin ι k)
    (complexify_matrixToFin_posSemidef A hA) hdet
  intro v hv hvk
  have hne : vectorFromFin (ι := ι) v ≠ 0 := by
    intro hz
    apply hv
    rw [← vectorToFin_fromFin v, hz]
    rfl
  have ht := hT (vectorFromFin v) hne hvk
  rw [← quaternionForm_matrixToFin, vectorToFin_fromFin] at ht
  exact ht

end OAI.Analysis.Calculus.Quaternion
end
end WrapFile0340

noncomputable section WrapFile0341
noncomputable section
namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fiberCofactor {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    Matrix (Index d) (Index d) (Quaternion ℝ) := OAI.Analysis.Calculus.Quaternion.indexedCofactor (fiberHessian w a z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberHessian_isHermitian {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : (fiberHessian w a z).IsHermitian := by
  rw [fiberHessian_factorization w a z hY]
  apply Matrix.ext
  intro i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Quaternion.star_smul,
    Matrix.mul_apply, star_sum, star_mul, star_star]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberHessian_posSemidef {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : (OAI.OLinearAlgebra.Moore.complexify (fiberHessian w a z)).PosSemidef :=
  (OAI.Analysis.Calculus.Quaternion.indexed_complexify_posSemidef_iff _ (fiberHessian_isHermitian w a z hY)).mpr
    (fiberHessian_nonneg w a z hY)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberHessian_mooreDet_zero {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : OAI.Analysis.Calculus.Quaternion.indexedMooreDet (fiberHessian w a z) = 0 := by
  apply OAI.Analysis.Calculus.Quaternion.indexedMooreDet_zero_of_kernel _ (fiberHessian_isHermitian w a z hY)
    (fun b => complexK (fiberKernelVector z b)) _ (fiberHessian_kernel w a z hY)
  intro hz
  have h := congrFun hz none
  simp [fiberKernelVector] at h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberCofactor_isHermitian {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    (fiberCofactor w a z).IsHermitian := OAI.Analysis.Calculus.Quaternion.indexedCofactor_isHermitian _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberCofactor_posSemidef {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : (OAI.OLinearAlgebra.Moore.complexify (fiberCofactor w a z)).PosSemidef :=
  OAI.Analysis.Calculus.Quaternion.indexedCofactor_posSemidef _ (fiberHessian_posSemidef w a z hY)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberCofactor_nonneg {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (v : Index d → Quaternion ℝ) :
    0 ≤ (star v ⬝ᵥ (fiberCofactor w a z *ᵥ v)).re :=
  (OAI.Analysis.Calculus.Quaternion.indexed_complexify_posSemidef_iff _ (fiberCofactor_isHermitian w a z)).mp
    (fiberCofactor_posSemidef w a z hY) v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberCofactor_image_in_kernel {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (v : Index d → Quaternion ℝ) :
    fiberHessian w a z *ᵥ (fiberCofactor w a z *ᵥ v) = 0 :=
  OAI.Analysis.Calculus.Quaternion.indexedCofactor_image_in_kernel _ (fiberHessian_isHermitian w a z hY)
    (fiberHessian_mooreDet_zero w a z hY) v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberCofactor_tangent_phi {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (ha : a ≠ 0) (hY : z none ≠ 0) (v : Index d → Quaternion ℝ) :
    (∑ b, complexK (phaseRow (ratio z) b) * (fiberCofactor w a z *ᵥ v) b) = 0 :=
  fiberHessian_kernel_tangent_phi w a z _ ha hY (fiberCofactor_image_in_kernel w a z hY v)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberCofactor_orthogonal_gradient {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (v : Index d → Quaternion ℝ) :
    star (fiberGradient w a z) ⬝ᵥ (fiberCofactor w a z *ᵥ v) = 0 :=
  fiberHessian_kernel_orthogonal_gradient w a z hY _ (fiberCofactor_image_in_kernel w a z hY v)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberCofactor_background {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (ha : a ≠ 0) (hY : z none ≠ 0) (v : Index d → Quaternion ℝ) :
    backgroundHessian z *ᵥ (fiberCofactor w a z *ᵥ v) = 0 :=
  fiberHessian_kernel_background w a z _ ha hY (fiberCofactor_image_in_kernel w a z hY v)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberHessian_pos_on_Y_zero {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0) (v : Index d → Quaternion ℝ)
    (hv : v ≠ 0) (hvY : v none = 0) :
    0 < (star v ⬝ᵥ (fiberHessian w a z *ᵥ v)).re := by
  have hJ : quaternionFiberJacobian w a z *ᵥ v ≠ 0 := by
    intro h
    apply hv
    have he := quaternionFiberJacobian_kernel_unique w a z v hw ha hY h
    funext b
    simp only [congrFun he b, hvY, mul_zero, Pi.zero_apply]
  rw [fiberHessian_factorization w a z hY, Matrix.smul_mulVec, dotProduct_smul]
  simpa only [Quaternion.re_smul, smul_eq_mul] using
    mul_pos (by norm_num : (0 : ℝ) < 4)
      (OAI.Analysis.Calculus.Quaternion.quaternionGram_pos (quaternionFiberJacobian w a z) v hJ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberCofactor_YY_pos {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0) :
    0 < (fiberCofactor w a z none none).re :=
  OAI.Analysis.Calculus.Quaternion.indexedCofactor_diag_pos _ none (fiberHessian_posSemidef w a z hY)
    (fiberHessian_mooreDet_zero w a z hY) (fiberHessian_pos_on_Y_zero w a z hw ha hY)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberCofactor_divergence_zero {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p => fderiv ℝ (fiberCofactor w a) z
      (OAI.Analysis.Calculus.Quaternion.imaginaryDirection p.1 p.2)) b = 0 := by
  exact OAI.Analysis.Calculus.Quaternion.indexedCofactor_directionalHessian_divergence OAI.Analysis.Calculus.Quaternion.threeSlots
    (fun p => OAI.Analysis.Calculus.Quaternion.imaginaryDirection p.1 p.2)
    ((contDiffAt_fiberDefining w a z hY).of_le (by simp)) b

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_fiberHessian {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : ContDiffAt ℝ ⊤ (fiberHessian w a) z := by
  have hH : ContDiffAt ℝ ⊤ (fderiv ℝ (fderiv ℝ (fiberDefining w a))) z :=
    ((contDiffAt_fiberDefining w a z hY).fderiv_right (m := ⊤) (by simp)).fderiv_right
      (m := ⊤) (by simp)
  have he : ContDiffAt ℝ ⊤
      (OAI.Analysis.Calculus.Quaternion.directionalRealHessian (fun p => OAI.Analysis.Calculus.Quaternion.imaginaryDirection (ι := Index d) p.1 p.2)
        (fiberDefining w a)) z := by
    apply contDiffAt_pi.mpr
    intro p
    apply contDiffAt_pi.mpr
    intro q
    exact (hH.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  simpa only using! (OAI.Analysis.Calculus.Quaternion.hessianCLM OAI.Analysis.Calculus.Quaternion.threeSlots).contDiff.contDiffAt.comp z he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_fiberCofactor {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : ContDiffAt ℝ ⊤ (fiberCofactor w a) z :=
  (OAI.Analysis.Calculus.Quaternion.contDiff_indexedCofactor ⊤).contDiffAt.comp z (contDiffAt_fiberHessian w a z hY)

end OAI.Analysis.Calculus.Current
end
end WrapFile0341

noncomputable section WrapFile0348
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open MeasureTheory OAI.OLinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder Topology

variable {ι α : Type*} [Fintype ι] [MeasurableSpace α]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : NormedAddCommGroup (Matrix ι ι Q) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Q))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : NormedSpace ℝ (Matrix ι ι Q) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Q))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : ContinuousSMul ℝ (Matrix ι ι Q) :=
  inferInstanceAs (ContinuousSMul ℝ (ι → ι → Q))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : ContinuousENorm (Matrix ι ι Q) :=
  inferInstanceAs (ContinuousENorm (ι → ι → Q))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def currentRowCLM (r v : ι → Q) : Matrix ι ι Q →L[ℝ] Q :=
  ({ toFun := fun A => r ⬝ᵥ (A *ᵥ v)
     map_add' := by intros; simp [Matrix.add_mulVec, dotProduct_add]
     map_smul' := by intros; simp [Matrix.smul_mulVec, dotProduct_smul] } :
    Matrix ι ι Q →ₗ[ℝ] Q).toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def currentQuadraticCLM (v : ι → Q) : Matrix ι ι Q →L[ℝ] ℝ :=
  ({ toFun := fun A => (star v ⬝ᵥ (A *ᵥ v)).re
     map_add' := by intros; simp [Matrix.add_mulVec, dotProduct_add]
     map_smul' := by intros; simp [Matrix.smul_mulVec, dotProduct_smul] } :
    Matrix ι ι Q →ₗ[ℝ] ℝ).toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def currentStarCLM : Matrix ι ι Q →L[ℝ] Matrix ι ι Q :=
  ({ toFun := Matrix.conjTranspose
     map_add' := Matrix.conjTranspose_add
     map_smul' := by
       intro c A
       apply Matrix.ext
       intro i j
       simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Quaternion.star_smul,
         RingHom.id_apply] } : Matrix ι ι Q →ₗ[ℝ] Matrix ι ι Q).toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_current_isHermitian {μ : Measure α} {A : α → Matrix ι ι Q}
    (hA : Integrable A μ) (hH : ∀ᵐ x ∂μ, (A x).IsHermitian) :
    (∫ x, A x ∂μ).IsHermitian := by
  change currentStarCLM (∫ x, A x ∂μ) = ∫ x, A x ∂μ
  have hc : currentStarCLM (∫ x, A x ∂μ) = ∫ x, currentStarCLM (A x) ∂μ := by
    simpa only using! (currentStarCLM.integral_comp_comm hA).symm
  rw [hc]
  exact integral_congr_ae hH

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_current_row_zero {μ : Measure α} {A : α → Matrix ι ι Q}
    (hA : Integrable A μ) (r v : ι → Q)
    (hzero : ∀ᵐ x ∂μ, r ⬝ᵥ (A x *ᵥ v) = 0) :
    r ⬝ᵥ ((∫ x, A x ∂μ) *ᵥ v) = 0 := by
  change currentRowCLM r v (∫ x, A x ∂μ) = 0
  have hc : currentRowCLM r v (∫ x, A x ∂μ) = ∫ x, currentRowCLM r v (A x) ∂μ := by
    simpa only using! ((currentRowCLM r v).integral_comp_comm hA).symm
  rw [hc]
  simpa using! integral_congr_ae hzero

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_current_quadratic_nonneg {μ : Measure α} {A : α → Matrix ι ι Q}
    (hA : Integrable A μ) (v : ι → Q)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ (star v ⬝ᵥ (A x *ᵥ v)).re) :
    0 ≤ (star v ⬝ᵥ ((∫ x, A x ∂μ) *ᵥ v)).re := by
  change 0 ≤ currentQuadraticCLM v (∫ x, A x ∂μ)
  have hc : currentQuadraticCLM v (∫ x, A x ∂μ) = ∫ x, currentQuadraticCLM v (A x) ∂μ := by
    simpa only using! ((currentQuadraticCLM v).integral_comp_comm hA).symm
  rw [hc]
  exact integral_nonneg_of_ae hpos

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_current_posSemidef {μ : Measure α} {A : α → Matrix ι ι Q}
    (hA : Integrable A μ) (hpos : ∀ᵐ x ∂μ, (OAI.OLinearAlgebra.Moore.complexify (A x)).PosSemidef) :
    (OAI.OLinearAlgebra.Moore.complexify (∫ x, A x ∂μ)).PosSemidef := by
  have hH : ∀ᵐ x ∂μ, (A x).IsHermitian := by
    apply hpos.mono
    intro x hx
    apply OAI.OLinearAlgebra.Moore.complexify_injective
    rw [OAI.OLinearAlgebra.Moore.complexify_star]
    exact hx.isHermitian
  apply (indexed_complexify_posSemidef_iff _ (integral_current_isHermitian hA hH)).mpr
  intro v
  apply integral_current_quadratic_nonneg hA v
  filter_upwards [hpos, hH] with x hx hh
  exact (indexed_complexify_posSemidef_iff _ hh).mp hx v

variable {E σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype σ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def currentDivergenceCLM (e : σ → Q) (d : ι × σ → E) (b : ι) :
    (E →L[ℝ] Matrix ι ι Q) →L[ℝ] Q :=
  ({ toFun := fun L => strongDivergence e (fun p => L (d p)) b
     map_add' := by
       intros
       simp [strongDivergence, mul_add, Finset.sum_add_distrib]
     map_smul' := by
       intros
       simp [strongDivergence, Finset.smul_sum] } :
    (E →L[ℝ] Matrix ι ι Q) →ₗ[ℝ] Q).toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_current_divergence_zero
    {μ : Measure α} (A : E → α → Matrix ι ι Q) {x : E} {s : Set E} (hs : s ∈ 𝓝 x)
    (bound : α → ℝ) (hbound : Integrable bound μ)
    (hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (A y) μ) (hA : Integrable (A x) μ)
    (hDmeas : AEStronglyMeasurable (fun t => fderiv ℝ (fun y => A y t) x) μ)
    (hD : ∀ᵐ t ∂μ, ∀ y ∈ s, DifferentiableAt ℝ (fun z => A z t) y)
    (hDbound : ∀ᵐ t ∂μ, ∀ y ∈ s,
      ‖(fderiv ℝ (fun z => A z t) y : E →L[ℝ] (ι → ι → Q))‖ ≤ bound t)
    (e : σ → Q) (d : ι × σ → E) (b : ι)
    (hzero : ∀ᵐ t ∂μ, strongDivergence e
      (fun p => fderiv ℝ (fun y => A y t) x (d p)) b = 0) :
    strongDivergence e (fun p => fderiv ℝ (fun y => ∫ t, A y t ∂μ) x (d p)) b = 0 := by
  change currentDivergenceCLM e d b (fderiv ℝ (fun y => ∫ t, A y t ∂μ) x) = 0
  simpa only using! integral_fderiv_linear_zero A hs bound hbound hmeas hA hDmeas hD hDbound
    (currentDivergenceCLM e d b) hzero

end OAI.Analysis.Calculus.Quaternion
end
end WrapFile0348

noncomputable section WrapFile0342
noncomputable section
namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem complexK_apply_explicit (c : ℂ) :
    complexK c = (⟨c.re, 0, 0, c.im⟩ : Quaternion ℝ) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberCofactor_column {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0) (i j : Index d) :
    fiberCofactor w a z i j =
      complexK (fiberKernelVector z i) * fiberCofactor w a z none j := by
  have h := fiberHessian_kernel_unique w a z _ hw ha hY
    (fiberCofactor_image_in_kernel w a z hY (Pi.single j 1))
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun h i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberCofactor_entry {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0) (i j : Index d) :
    fiberCofactor w a z i j = complexK (fiberKernelVector z i) *
      fiberCofactor w a z none none * star (complexK (fiberKernelVector z j)) := by
  rw [fiberCofactor_column w a z hw ha hY i j,
    ← (fiberCofactor_isHermitian w a z).apply none j,
    fiberCofactor_column w a z hw ha hY j none, star_mul,
    (fiberCofactor_isHermitian w a z).apply none none, mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberCofactor_rankOne {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0) :
    fiberCofactor w a z = (fiberCofactor w a z none none).re •
      OAI.Analysis.Calculus.Quaternion.outer (fun i => complexK (fiberKernelVector z i)) := by
  have hreal := Quaternion.star_eq_self.mp ((fiberCofactor_isHermitian w a z).apply none none)
  apply Matrix.ext
  intro i j
  rw [fiberCofactor_entry w a z hw ha hY i j, hreal]
  simp only [Matrix.smul_apply, OAI.Analysis.Calculus.Quaternion.outer, Quaternion.mul_coe_eq_smul, Quaternion.re_coe,
    smul_mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fiberTimeComponent {d : ℕ} (w a : ℝ) (z : Index d → ℂ) : ℝ :=
  ((fiberCofactor w a z none none - fiberCofactor w a z none (some none) -
    fiberCofactor w a z (some none) none +
    fiberCofactor w a z (some none) (some none)).re) / 2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberTimeComponent_formula {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0) :
    fiberTimeComponent w a z = (fiberCofactor w a z none none).re *
      Complex.normSq (fiberDenominator (ratio z)) / 2 := by
  unfold fiberTimeComponent
  rw [fiberCofactor_rankOne w a z hw ha hY]
  simp only [Matrix.smul_apply, OAI.Analysis.Calculus.Quaternion.outer, fiberKernelVector, map_one, star_one, one_mul, mul_one]
  simp only [complexK_apply_explicit]
  simp [fiberDenominator, Complex.normSq_apply]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberTimeComponent_pos {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hD : fiberDenominator (ratio z) ≠ 0) : 0 < fiberTimeComponent w a z := by
  rw [fiberTimeComponent_formula w a z hw ha hY]
  exact div_pos (mul_pos (fiberCofactor_YY_pos w a z hw ha hY)
    (Complex.normSq_pos.mpr hD)) (by norm_num)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberTimeComponent_pos_on_fiber {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (ha : a ≠ 0) (hY : z none ≠ 0) (hr : fiberDefining (1 / 10) a z ≤ 0) :
    0 < fiberTimeComponent (1 / 10) a z :=
  fiberTimeComponent_pos _ a z (by norm_num) ha hY (fiberDenominator_ne_zero_on_fiber a z hr)

end OAI.Analysis.Calculus.Current
end
end WrapFile0342

noncomputable section WrapFile0349
noncomputable section
namespace OAI.Analysis.Calculus.Current

open MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder

variable {d : ℕ} {ι α : Type*} [Fintype ι] [MeasurableSpace α]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : ContinuousENorm (Matrix (Index d) (Index d) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousENorm (Index d → Index d → Quaternion ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def averagedWaveCurrent (μ : Measure α) (shift : α → Index d → ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) : Matrix (Index d) (Index d) (Quaternion ℝ) :=
  ∫ t, waveCurrent κ cR cI v (x + shift t) z ∂μ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem averagedWaveCurrent_isHermitian (μ : Measure α) (shift : α → Index d → ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ) :
    (averagedWaveCurrent μ shift κ cR cI v x z).IsHermitian :=
  OAI.Analysis.Calculus.Quaternion.integral_current_isHermitian hA (Filter.Eventually.of_forall fun _ => waveCurrent_isHermitian ..)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem averagedWaveCurrent_nonneg (μ : Measure α) (shift : α → Index d → ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ)
    (ξ : Index d → Quaternion ℝ) :
    0 ≤ (star ξ ⬝ᵥ (averagedWaveCurrent μ shift κ cR cI v x z *ᵥ ξ)).re :=
  OAI.Analysis.Calculus.Quaternion.integral_current_quadratic_nonneg hA ξ
    (Filter.Eventually.of_forall fun _ => waveCurrent_quadratic_nonneg ..)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem averagedWaveCurrent_tangent (μ : Measure α) (shift : α → Index d → ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ)
    (ξ : Index d → Quaternion ℝ) :
    (∑ b, complexK (phaseRow (ratio z) b) *
      (averagedWaveCurrent μ shift κ cR cI v x z *ᵥ ξ) b) = 0 :=
  OAI.Analysis.Calculus.Quaternion.integral_current_row_zero hA _ ξ
    (Filter.Eventually.of_forall fun _ => waveCurrent_image_tangent ..)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def timeComponent (A : Matrix (Index d) (Index d) (Quaternion ℝ)) : ℝ :=
  (A none none - A none (some none) - A (some none) none + A (some none) (some none)).re / 2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def timeVector (d : ℕ) : Index d → Quaternion ℝ :=
  Pi.single none 1 - Pi.single (some none) 1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem timeComponent_eq_quadratic (A : Matrix (Index d) (Index d) (Quaternion ℝ)) :
    timeComponent A = (star (timeVector d) ⬝ᵥ (A *ᵥ timeVector d)).re / 2 := by
  simp [timeComponent, timeVector, dotProduct, Matrix.mulVec, Fintype.sum_option,
    Pi.single_apply]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem timeComponent_nonneg (A : Matrix (Index d) (Index d) (Quaternion ℝ))
    (hA : ∀ ξ, 0 ≤ (star ξ ⬝ᵥ (A *ᵥ ξ)).re) : 0 ≤ timeComponent A := by
  rw [timeComponent_eq_quadratic]
  exact div_nonneg (hA _) (by norm_num)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem timeComponent_add (A B : Matrix (Index d) (Index d) (Quaternion ℝ)) :
    timeComponent (A + B) = timeComponent A + timeComponent B := by
  simp [timeComponent]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem timeComponent_smul (r : ℝ) (A : Matrix (Index d) (Index d) (Quaternion ℝ)) :
    timeComponent (r • A) = r * timeComponent A := by
  simp [timeComponent]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def regularizedCurrent (μ : Measure α) (shift : α → Index d → ℝ) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) : Matrix (Index d) (Index d) (Quaternion ℝ) :=
  cutoffCurrent phaseCutoff a (averagedWaveCurrent μ shift κ cR cI v) x z +
    h ^ (50 * (d + 1)) • fiberCofactor (1 / 10) a z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regularizedCurrent_isHermitian (μ : Measure α) (shift : α → Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ) :
    (regularizedCurrent μ shift h a κ cR cI v x z).IsHermitian := by
  apply Matrix.IsHermitian.add
  · exact cutoffCurrent_isHermitian _ _ _ _ _
      (averagedWaveCurrent_isHermitian μ shift κ cR cI v x z hA)
  · apply Matrix.ext
    intro i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Quaternion.star_smul,
      (fiberCofactor_isHermitian (1 / 10) a z).apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regularizedCurrent_nonneg (μ : Measure α) (shift : α → Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hh : 0 ≤ h) (hY : z none ≠ 0)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ)
    (ξ : Index d → Quaternion ℝ) :
    0 ≤ (star ξ ⬝ᵥ (regularizedCurrent μ shift h a κ cR cI v x z *ᵥ ξ)).re := by
  simp only [regularizedCurrent, Matrix.add_mulVec, dotProduct_add, Quaternion.re_add,
    Matrix.smul_mulVec, dotProduct_smul, Quaternion.re_smul, smul_eq_mul]
  exact add_nonneg
    (cutoffCurrent_quadratic_nonneg _ _ _ _ _ (phaseCutoff_nonneg _)
      (averagedWaveCurrent_nonneg μ shift κ cR cI v x z hA) ξ)
    (mul_nonneg (pow_nonneg hh _) (fiberCofactor_nonneg _ a z hY ξ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regularizedCurrent_tangent (μ : Measure α) (shift : α → Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ)
    (ξ : Index d → Quaternion ℝ) :
    (∑ b, complexK (phaseRow (ratio z) b) *
      (regularizedCurrent μ shift h a κ cR cI v x z *ᵥ ξ) b) = 0 := by
  simp only [regularizedCurrent, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, mul_add, mul_smul_comm, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [cutoffCurrent_image_tangent _ _ _ _ _
    (averagedWaveCurrent_tangent μ shift κ cR cI v x z hA),
    fiberCofactor_tangent_phi _ a z ha hY ξ, smul_zero, add_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regularizedCurrent_time_pos (μ : Measure α) (shift : α → Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hh : 0 < h) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hr : fiberDefining (1 / 10) a z ≤ 0)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ) :
    0 < timeComponent (regularizedCurrent μ shift h a κ cR cI v x z) := by
  rw [regularizedCurrent, timeComponent_add, timeComponent_smul]
  apply add_pos_of_nonneg_of_pos
  · exact timeComponent_nonneg _ (cutoffCurrent_quadratic_nonneg _ _ _ _ _
      (phaseCutoff_nonneg _) (averagedWaveCurrent_nonneg μ shift κ cR cI v x z hA))
  · exact mul_pos (pow_pos hh _) (fiberTimeComponent_pos_on_fiber a z ha hY hr)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regularizedCurrent_posSemidef (μ : Measure α) (shift : α → Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hh : 0 ≤ h) (hY : z none ≠ 0)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ) :
    (OAI.OLinearAlgebra.Moore.complexify (regularizedCurrent μ shift h a κ cR cI v x z)).PosSemidef :=
  (OAI.Analysis.Calculus.Quaternion.indexed_complexify_posSemidef_iff _
    (regularizedCurrent_isHermitian μ shift h a κ cR cI v x z hA)).mpr
      (regularizedCurrent_nonneg μ shift h a κ cR cI v x z hh hY hA)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regularizedCurrent_background_mulVec (μ : Measure α) (shift : α → Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ)
    (ξ : Index d → Quaternion ℝ) :
    backgroundHessian z *ᵥ (regularizedCurrent μ shift h a κ cR cI v x z *ᵥ ξ) = 0 := by
  rw [backgroundHessian_formula z hY, Matrix.smul_mulVec]
  have hzero : OAI.Analysis.Calculus.Quaternion.outer (fun b => complexK (star (phaseRow (ratio z) b))) *ᵥ
      (regularizedCurrent μ shift h a κ cR cI v x z *ᵥ ξ) = 0 := by
    funext b
    rw [OAI.Analysis.Calculus.Quaternion.outer_mulVec]
    simp only [← complexK_star, star_star,
      regularizedCurrent_tangent μ shift h a κ cR cI v x z ha hY hA ξ,
      mul_zero, Pi.zero_apply]
  rw [hzero, smul_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regularizedCurrent_background_mul (μ : Measure α) (shift : α → Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ) :
    backgroundHessian z * regularizedCurrent μ shift h a κ cR cI v x z = 0 := by
  apply Matrix.ext
  intro i j
  have hh := regularizedCurrent_background_mulVec μ shift h a κ cR cI v x z ha hY hA
    (Pi.single j 1)
  rw [Matrix.mulVec_mulVec] at hh
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply, Matrix.zero_apply]
    using congrFun hh i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regularizedCurrent_background_pairing (μ : Measure α) (shift : α → Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ) :
    (backgroundHessian z * regularizedCurrent μ shift h a κ cR cI v x z).trace.re = 0 := by
  rw [regularizedCurrent_background_mul μ shift h a κ cR cI v x z ha hY hA]
  simp

end OAI.Analysis.Calculus.Current
end
end WrapFile0349

noncomputable section WrapFile0351
noncomputable section
namespace OAI.Analysis.Calculus.Current

open MeasureTheory OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise Topology

variable {d : ℕ} {ι α : Type*} [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def waveField (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (q : CurrentSpace d) :
    Matrix (Index d) (Index d) (Quaternion ℝ) := waveCurrent κ cR cI v q.1 q.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def currentNonzeroDomain (d : ℕ) : Set (CurrentSpace d) := {q | q.2 none ≠ 0}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_currentNonzeroDomain : IsOpen (currentNonzeroDomain d) :=
  isOpen_ne.preimage ((continuous_apply none).comp continuous_snd)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_waveField (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d) :
    ContDiffAt ℝ ⊤ (waveField κ cR cI v) q := by
  apply contDiffAt_pi.mpr
  intro a
  apply contDiffAt_pi.mpr
  intro b
  exact contDiffAt_waveCurrent κ cR cI v q.1 q.2 hq a b

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_waveField (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    ContDiffOn ℝ ⊤ (waveField κ cR cI v) (currentNonzeroDomain d) :=
  fun q hq => (contDiffAt_waveField κ cR cI v q hq).contDiffWithinAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveField_divergence_zero (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun p => fderiv ℝ (waveField κ cR cI v) q (currentDirection p)) b = 0 := by
  have hd := (contDiffAt_waveField κ cR cI v q hq).differentiableAt (by simp)
  change OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots
    (fun p => fderiv ℝ (fun y : CurrentSpace d => waveCurrent κ cR cI v y.1 y.2)
      (q.1, q.2) (currentDirection p)) b = 0
  simp_rw [fderiv_currentDirection hd]
  exact waveCurrent_strongDivergence κ cR cI v q.1 q.2 hq b

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def shiftedWave (shift : α → Index d → ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (t : α) : Matrix (Index d) (Index d) (Quaternion ℝ) :=
  waveField κ cR cI v (q + (shift t, 0))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem shiftedWave_mem (shift : α → Index d → ℝ) (q : CurrentSpace d) (t : α)
    (hq : q ∈ currentNonzeroDomain d) : q + (shift t, 0) ∈ currentNonzeroDomain d := by
  simpa [currentNonzeroDomain] using hq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_shiftedWave (shift : α → Index d → ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (q : CurrentSpace d) (t : α)
    (hq : q ∈ currentNonzeroDomain d) :
    HasFDerivAt (fun y => shiftedWave shift κ cR cI v y t)
      (fderiv ℝ (waveField κ cR cI v) (q + (shift t, 0))) q := by
  have hf := (contDiffAt_waveField κ cR cI v _ (shiftedWave_mem shift q t hq)).differentiableAt
    (by simp)
  simpa only [ContinuousLinearMap.comp_id] using!
    hf.hasFDerivAt.comp q ((hasFDerivAt_id q).add_const (shift t, 0))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_shiftedWave (shift : α → Index d → ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (q : CurrentSpace d) (t : α)
    (hq : q ∈ currentNonzeroDomain d) :
    fderiv ℝ (fun y => shiftedWave shift κ cR cI v y t) q =
      fderiv ℝ (waveField κ cR cI v) (q + (shift t, 0)) := by
  simpa only using! (hasFDerivAt_shiftedWave shift κ cR cI v q t hq).fderiv

section Compact
variable [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] (μ : Measure α) [IsFiniteMeasure μ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : ContinuousENorm (Matrix (Index d) (Index d) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousENorm (Index d → Index d → Quaternion ℝ))

omit [CompactSpace α] [T2Space α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuousOn_shiftedWave (shift : α → Index d → ℝ) (hshift : Continuous shift)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    ContinuousOn (Function.uncurry (shiftedWave shift κ cR cI v))
      (currentNonzeroDomain d ×ˢ Set.univ) := by
  exact (contDiffOn_waveField κ cR cI v).continuousOn.comp
    (continuous_fst.add ((hshift.comp continuous_snd).prodMk continuous_const)).continuousOn
    (fun p hp => shiftedWave_mem shift p.1 p.2 hp.1)

omit [CompactSpace α] [T2Space α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuousOn_fderiv_shiftedWave (shift : α → Index d → ℝ) (hshift : Continuous shift)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    ContinuousOn (fun p : CurrentSpace d × α =>
      fderiv ℝ (fun y => shiftedWave shift κ cR cI v y p.2) p.1)
      (currentNonzeroDomain d ×ˢ Set.univ) := by
  have hc : ContinuousOn (fun p : CurrentSpace d × α =>
      fderiv ℝ (waveField κ cR cI v) (p.1 + (shift p.2, 0)))
      (currentNonzeroDomain d ×ˢ Set.univ) :=
    ((contDiffOn_waveField κ cR cI v).continuousOn_fderiv_of_isOpen
    isOpen_currentNonzeroDomain (by simp)).comp
      (continuous_fst.add ((hshift.comp continuous_snd).prodMk continuous_const)).continuousOn
        (fun p hp => shiftedWave_mem shift p.1 p.2 hp.1)
  apply hc.congr
  intro p hp
  exact fderiv_shiftedWave shift κ cR cI v p.1 p.2 hp.1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_shiftedWave (shift : α → Index d → ℝ) (hshift : Continuous shift)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (q : CurrentSpace d)
    (hq : q ∈ currentNonzeroDomain d) : Integrable (shiftedWave shift κ cR cI v q) μ := by
  have hc := OAI.Analysis.Calculus.Quaternion.continuous_section_of_continuousOn _ (continuousOn_shiftedWave shift hshift κ cR cI v) hq
  simpa only [IntegrableOn, Measure.restrict_univ] using!
    hc.continuousOn.integrableOn_compact (μ := μ) isCompact_univ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_waveCurrent_translate (shift : α → Index d → ℝ) (hshift : Continuous shift)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ := by
  have hh := integrable_shiftedWave μ shift hshift κ cR cI v (x, z) hY
  have he : shiftedWave shift κ cR cI v (x, z) =
      (fun t => waveCurrent κ cR cI v (x + shift t) z) := by
    funext t
    simp [shiftedWave, waveField]
  rw [he] at hh
  exact hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiableAt_averagedWaveCurrent (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d) :
    DifferentiableAt ℝ (fun y : CurrentSpace d => averagedWaveCurrent μ shift κ cR cI v y.1 y.2) q := by
  have hd := OAI.Analysis.Calculus.Quaternion.hasFDerivAt_integral_compact isOpen_currentNonzeroDomain
    (shiftedWave shift κ cR cI v) hq
    (continuousOn_shiftedWave shift hshift κ cR cI v)
    (continuousOn_fderiv_shiftedWave shift hshift κ cR cI v)
    (fun y hy t => (hasFDerivAt_shiftedWave shift κ cR cI v y t hy).differentiableAt)
    (μ := μ)
  simpa only [shiftedWave, waveField, averagedWaveCurrent, Prod.fst_add, Prod.snd_add, add_zero] using! hd.differentiableAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem averagedWaveCurrent_divergence_zero (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p =>
      fderiv ℝ (fun y : CurrentSpace d => averagedWaveCurrent μ shift κ cR cI v y.1 y.2)
        q (currentDirection p)) b = 0 := by
  have hz : ∀ᵐ t ∂μ, OAI.Analysis.Calculus.Quaternion.currentDivergenceCLM OAI.Analysis.Calculus.Quaternion.threeSlots (currentDirection (d := d)) b
      (fderiv ℝ (fun y => shiftedWave shift κ cR cI v y t) q) = 0 := by
    apply Filter.Eventually.of_forall
    intro t
    rw [fderiv_shiftedWave shift κ cR cI v q t hq]
    exact waveField_divergence_zero κ cR cI v _ (shiftedWave_mem shift q t hq) b
  have hc := OAI.Analysis.Calculus.Quaternion.integral_fderiv_linear_zero_compact isOpen_currentNonzeroDomain
    (shiftedWave shift κ cR cI v) hq
    (continuousOn_shiftedWave shift hshift κ cR cI v)
    (continuousOn_fderiv_shiftedWave shift hshift κ cR cI v)
    (fun y hy t => (hasFDerivAt_shiftedWave shift κ cR cI v y t hy).differentiableAt)
    (OAI.Analysis.Calculus.Quaternion.currentDivergenceCLM OAI.Analysis.Calculus.Quaternion.threeSlots (currentDirection (d := d)) b) hz
  have he : (fun y => ∫ t, shiftedWave shift κ cR cI v y t ∂μ) =
      (fun y : CurrentSpace d => averagedWaveCurrent μ shift κ cR cI v y.1 y.2) := by
    funext y
    simp only [shiftedWave, waveField, averagedWaveCurrent, Prod.fst_add, Prod.snd_add, add_zero]
  rw [he] at hc
  exact hc

end Compact
end OAI.Analysis.Calculus.Current
end
end WrapFile0351

noncomputable section WrapFile0352
noncomputable section
namespace OAI.Analysis.Calculus.Current

open MeasureTheory OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem fderiv_snd_value {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} (q : E × F) (hf : DifferentiableAt ℝ f q.2) :
    fderiv ℝ (fun y : E × F => f y.2) q =
      (fderiv ℝ f q.2).comp (ContinuousLinearMap.snd ℝ E F) := by
  simpa only using! (hf.hasFDerivAt.comp q (ContinuousLinearMap.snd ℝ E F).hasFDerivAt).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem differentiableAt_add_smul_value {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {q : E} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) (c : ℝ) :
    DifferentiableAt ℝ (fun y => f y + c • g y) q :=
  hf.add (hg.const_smul c)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem fderiv_add_smul_value {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {q : E} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) (c : ℝ) (v : E) :
    fderiv ℝ (fun y => f y + c • g y) q v =
      fderiv ℝ f q v + c • fderiv ℝ g q v := by
  simpa only [add_apply, smul_apply] using!
    congrArg (fun L => L v) (hf.hasFDerivAt.add (hg.hasFDerivAt.const_smul c)).fderiv

variable {d : ℕ} {ι α : Type*} [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : NormedAddCommGroup (Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q) :=
  inferInstanceAs (NormedAddCommGroup (Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : NormedSpace ℝ (Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q) :=
  inferInstanceAs (NormedSpace ℝ (Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : ContinuousSMul ℝ (Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q) :=
  inferInstanceAs (ContinuousSMul ℝ (Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : ContinuousConstSMul ℝ (Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q) :=
  inferInstanceAs (ContinuousConstSMul ℝ (Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiableAt_cutoffCurrent (g : ℂ → ℝ) (a : ℝ)
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d)
    (hg : DifferentiableAt ℝ g (phi q.2 / (a : ℂ)))
    (hA : DifferentiableAt ℝ (fun y : CurrentSpace d => A y.1 y.2) q) :
    DifferentiableAt ℝ (fun y : CurrentSpace d => cutoffCurrent g a A y.1 y.2) q := by
  have hφ := (differentiableAt_phi q.2 hq).restrictScalars ℝ
  have hscale : DifferentiableAt ℝ (fun z : ℂ => z / (a : ℂ)) (phi q.2) := by fun_prop
  have hgs : DifferentiableAt ℝ (fun z : Index d → ℂ => g (phi z / (a : ℂ))) q.2 :=
    hg.comp q.2 (hscale.comp q.2 hφ)
  exact (hgs.comp q differentiableAt_snd).smul hA

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiableAt_fiberCofactor_field (w a : ℝ) (q : CurrentSpace d)
    (hq : q ∈ currentNonzeroDomain d) :
    DifferentiableAt ℝ (fun y : CurrentSpace d => fiberCofactor w a y.2) q :=
  ((contDiffAt_fiberCofactor w a q.2 hq).differentiableAt (by simp)).comp q
    differentiableAt_snd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberCofactor_field_divergence_zero (w a : ℝ) (q : CurrentSpace d)
    (hq : q ∈ currentNonzeroDomain d) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p =>
      fderiv ℝ (fun y : CurrentSpace d => fiberCofactor w a y.2) q
        (currentDirection p)) b = 0 := by
  have hC := (contDiffAt_fiberCofactor w a q.2 hq).differentiableAt (by simp)
  change DifferentiableAt ℝ (fun z : Index d → ℂ =>
    (fiberCofactor w a z : Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q)) q.2 at hC
  have hF : fderiv ℝ (fun y : CurrentSpace d => fiberCofactor w a y.2) q =
      (fderiv ℝ (fiberCofactor w a) q.2).comp
        (ContinuousLinearMap.snd ℝ (Index d → ℝ) (Index d → ℂ)) := by
    simpa only using! fderiv_snd_value q hC
  simp only [hF, ContinuousLinearMap.comp_apply]
  change OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p =>
    fderiv ℝ (fiberCofactor w a) q.2 ((currentDirection p).2)) b = 0
  simp only [currentDirection_snd]
  exact fiberCofactor_divergence_zero w a q.2 hq b

section Compact
variable [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] (μ : Measure α) [IsFiniteMeasure μ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoff_averagedWaveCurrent_divergence_zero (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (g : ℂ → ℝ) (a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (q : CurrentSpace d)
    (hq : q ∈ currentNonzeroDomain d)
    (hg : DifferentiableAt ℝ g (phi q.2 / (a : ℂ))) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p => fderiv ℝ
      (fun y : CurrentSpace d =>
        cutoffCurrent g a (averagedWaveCurrent μ shift κ cR cI v) y.1 y.2) q
      (currentDirection p)) b = 0 := by
  have hA := differentiableAt_averagedWaveCurrent μ shift hshift κ cR cI v q hq
  have hcut := differentiableAt_cutoffCurrent g a _ q hq hg hA
  have hdiv : ∀ b, OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots
      (threeSlotMatrixDerivative (averagedWaveCurrent μ shift κ cR cI v) q.1 q.2) b = 0 := by
    intro j
    simpa only [fderiv_currentDirection hA] using
      averagedWaveCurrent_divergence_zero μ shift hshift κ cR cI v q hq j
  have htan : ∀ b, ∑ c, complexK (phaseRow (ratio q.2) c) *
      averagedWaveCurrent μ shift κ cR cI v q.1 q.2 c b = 0 := by
    intro j
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using
      averagedWaveCurrent_tangent μ shift κ cR cI v q.1 q.2
        (integrable_waveCurrent_translate μ shift hshift κ cR cI v q.1 q.2 hq)
        (Pi.single j 1)
  simpa only [fderiv_currentDirection hcut] using
    cutoffCurrent_divergence_zero g a hq hg hA htan hdiv b

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiableAt_regularizedCurrent (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (h a : ℝ) (κ cR cI : ι → ℝ)
    (v : ι → Fin d → ℝ) (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d) :
    DifferentiableAt ℝ
      (fun y : CurrentSpace d => regularizedCurrent μ shift h a κ cR cI v y.1 y.2) q := by
  have hA := differentiableAt_averagedWaveCurrent μ shift hshift κ cR cI v q hq
  have hg := phaseCutoff_contDiff.differentiable (by simp) (phi q.2 / (a : ℂ))
  have hC := differentiableAt_fiberCofactor_field (1 / 10) a q hq
  change DifferentiableAt ℝ (fun y : CurrentSpace d =>
    (fiberCofactor (1 / 10) a y.2 : Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q)) q at hC
  simpa only using! differentiableAt_add_smul_value
    (differentiableAt_cutoffCurrent phaseCutoff a _ q hq hg hA) hC (h ^ (50 * (d + 1)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regularizedCurrent_divergence_zero (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (h a : ℝ) (κ cR cI : ι → ℝ)
    (v : ι → Fin d → ℝ) (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d)
    (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p => fderiv ℝ
      (fun y : CurrentSpace d => regularizedCurrent μ shift h a κ cR cI v y.1 y.2) q
      (currentDirection p)) b = 0 := by
  have hA := differentiableAt_averagedWaveCurrent μ shift hshift κ cR cI v q hq
  have hg := phaseCutoff_contDiff.differentiable (by simp) (phi q.2 / (a : ℂ))
  have hcut := differentiableAt_cutoffCurrent phaseCutoff a _ q hq hg hA
  have hC := differentiableAt_fiberCofactor_field (1 / 10) a q hq
  change DifferentiableAt ℝ (fun y : CurrentSpace d =>
    (fiberCofactor (1 / 10) a y.2 : Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q)) q at hC
  change DifferentiableAt ℝ (fun y : CurrentSpace d =>
    (cutoffCurrent phaseCutoff a (averagedWaveCurrent μ shift κ cR cI v) y.1 y.2 :
      Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q)) q at hcut
  have hF (p : Index d × Fin 3) : fderiv ℝ
      (fun y : CurrentSpace d => regularizedCurrent μ shift h a κ cR cI v y.1 y.2) q
        (currentDirection p) =
      fderiv ℝ (fun y : CurrentSpace d => cutoffCurrent phaseCutoff a
        (averagedWaveCurrent μ shift κ cR cI v) y.1 y.2) q (currentDirection p) +
      h ^ (50 * (d + 1)) • fderiv ℝ
        (fun y : CurrentSpace d => fiberCofactor (1 / 10) a y.2) q (currentDirection p) := by
    simpa only using! fderiv_add_smul_value hcut hC (h ^ (50 * (d + 1))) (currentDirection p)
  simp only [hF, OAI.Analysis.Calculus.Quaternion.strongDivergence_add, OAI.Analysis.Calculus.Quaternion.strongDivergence_smul,
    cutoff_averagedWaveCurrent_divergence_zero μ shift hshift phaseCutoff a κ cR cI v q hq hg b,
    fiberCofactor_field_divergence_zero (1 / 10) a q hq b, smul_zero, add_zero]

end Compact
end OAI.Analysis.Calculus.Current
end
end WrapFile0352

noncomputable section WrapFile0354
noncomputable section
namespace OAI.Analysis.Calculus.Current

open MeasureTheory OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff

variable {d : ℕ} {ι α : Type*} [Fintype ι]
  [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] (μ : Measure α) [IsFiniteMeasure μ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_averagedWaveCurrent (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    ContDiffOn ℝ ∞
      (fun q : CurrentSpace d => averagedWaveCurrent μ shift κ cR cI v q.1 q.2)
      (currentNonzeroDomain d) := by
  have hc := OAI.Analysis.Calculus.Quaternion.contDiffOn_integral_translate isOpen_currentNonzeroDomain
    (waveField κ cR cI v) ((contDiffOn_waveField κ cR cI v).of_le le_top)
    (fun t => (shift t, (0 : Index d → ℂ))) (hshift.prodMk continuous_const)
    (fun q hq t => shiftedWave_mem shift q t hq) (μ := μ)
  simpa only [waveField, averagedWaveCurrent, Prod.fst_add, Prod.snd_add, add_zero] using! hc

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_averagedWaveCurrent (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d) :
    ContDiffAt ℝ ∞
      (fun y : CurrentSpace d => averagedWaveCurrent μ shift κ cR cI v y.1 y.2) q :=
  (contDiffOn_averagedWaveCurrent μ shift hshift κ cR cI v q hq).contDiffAt
    (isOpen_currentNonzeroDomain.mem_nhds hq)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_regularizedCurrent (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d) :
    ContDiffAt ℝ ∞
      (fun y : CurrentSpace d => regularizedCurrent μ shift h a κ cR cI v y.1 y.2) q := by
  have hφ : ContDiffAt ℝ ∞ (phi : (Index d → ℂ) → ℂ) q.2 :=
    (contDiffAt_phi_real q.2 hq).of_le le_top
  have hg : ContDiffAt ℝ ∞ (fun y : CurrentSpace d => phaseCutoff (phi y.2 / (a : ℂ))) q :=
    (phaseCutoff_contDiff.contDiffAt.comp q.2 (hφ.div_const (a : ℂ))).comp q contDiffAt_snd
  have hA := contDiffAt_averagedWaveCurrent μ shift hshift κ cR cI v q hq
  have hC : ContDiffAt ℝ ∞ (fun y : CurrentSpace d =>
      (fiberCofactor (1 / 10) a y.2 : Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q)) q := by
    simpa only using! ((contDiffAt_fiberCofactor (1 / 10) a q.2 hq).of_le le_top).comp q
      contDiffAt_snd
  exact (hg.smul hA).add ((contDiffAt_const (c := h ^ (50 * (d + 1)))).smul hC)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_regularizedCurrent (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    ContDiffOn ℝ ∞
      (fun y : CurrentSpace d => regularizedCurrent μ shift h a κ cR cI v y.1 y.2)
      (currentNonzeroDomain d) :=
  fun q hq => (contDiffAt_regularizedCurrent μ shift hshift h a κ cR cI v q hq).contDiffWithinAt

end OAI.Analysis.Calculus.Current
end
end WrapFile0354

noncomputable section WrapFile0355
noncomputable section
namespace OAI.Analysis.Calculus.Current

open MeasureTheory
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev SpatialSpace (d : ℕ) := EuclideanSpace ℝ (Option (Fin d))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def kernelProfile (d : ℕ) (x : SpatialSpace d) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (-(2 * ((d : ℝ) + 1) + 4) / 2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem kernelProfile_pos (d : ℕ) (x : SpatialSpace d) : 0 < kernelProfile d x := by
  apply Real.rpow_pos_of_pos
  positivity

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_kernelProfile (d : ℕ) : Continuous (kernelProfile d) := by
  unfold kernelProfile
  have hc : Continuous (fun x : SpatialSpace d => (1 : ℝ) + ‖x‖ ^ 2) := by fun_prop
  exact hc.rpow_const (fun x => Or.inl (ne_of_gt (by positivity)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_kernelProfile (d : ℕ) : Integrable (kernelProfile d) := by
  apply integrable_rpow_neg_one_add_norm_sq
  simp only [SpatialSpace, finrank_euclideanSpace, Fintype.card_option, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one]
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_kernelProfile_pos (d : ℕ) : 0 < ∫ x, kernelProfile d x :=
  integral_pos_of_integrable_nonneg_nonzero (continuous_kernelProfile d)
    (integrable_kernelProfile d) (fun x => (kernelProfile_pos d x).le)
    (ne_of_gt (kernelProfile_pos d 0))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def kernelConstant (d : ℕ) : ℝ := (∫ x, kernelProfile d x)⁻¹

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem kernelConstant_pos (d : ℕ) : 0 < kernelConstant d :=
  inv_pos.mpr (integral_kernelProfile_pos d)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def smoothingKernel (d : ℕ) (h : ℝ) (x : SpatialSpace d) : ℝ :=
  kernelConstant d * (h ^ (d + 1))⁻¹ * kernelProfile d (h⁻¹ • x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothingKernel_pos (d : ℕ) (h : ℝ) (hh : 0 < h) (x : SpatialSpace d) :
    0 < smoothingKernel d h x := by
  exact mul_pos (mul_pos (kernelConstant_pos d) (inv_pos.mpr (pow_pos hh _)))
    (kernelProfile_pos d _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_smoothingKernel (d : ℕ) (h : ℝ) (hh : h ≠ 0) :
    Integrable (smoothingKernel d h) :=
  ((integrable_kernelProfile d).comp_smul (inv_ne_zero hh)).const_mul _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_smoothingKernel (d : ℕ) (h : ℝ) (hh : 0 < h) :
    ∫ x, smoothingKernel d h x = 1 := by
  simp only [smoothingKernel, integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (kernelProfile d) hh.le]
  simp only [SpatialSpace, finrank_euclideanSpace, Fintype.card_option, Fintype.card_fin,
    smul_eq_mul, kernelConstant]
  field_simp [ne_of_gt hh, ne_of_gt (integral_kernelProfile_pos d)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def sourceKernelMeasure (d : ℕ) (h : ℝ) : Measure (SpatialSpace d) :=
  volume.withDensity (fun x => ENNReal.ofReal (smoothingKernel d h x))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sourceKernelMeasure_isProbability (d : ℕ) (h : ℝ) (hh : 0 < h) :
    IsProbabilityMeasure (sourceKernelMeasure d h) := by
  constructor
  rw [sourceKernelMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_smoothingKernel d h hh.ne')
    (Filter.Eventually.of_forall fun x => (smoothingKernel_pos d h hh x).le)]
  rw [integral_smoothingKernel d h hh]
  simp

end OAI.Analysis.Calculus.Current
end
end WrapFile0355

noncomputable section WrapFile0365
noncomputable section
namespace OAI.Analysis.Calculus.Current

open MeasureTheory OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev SpatialCube (d : ℕ) := Option (Fin d) → Set.Icc (0 : ℝ) 100

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def wrapSpatial (d : ℕ) (x : SpatialSpace d) : SpatialCube d := fun i =>
  ⟨100 * Int.fract (x i / 100), by
    constructor
    · positivity
    · have hi := Int.fract_lt_one (x i / 100)
      linarith⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_wrapSpatial (d : ℕ) : Measurable (wrapSpatial d) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.subtype_mk
  have hi : Measurable (fun x : SpatialSpace d => x i / 100) := by fun_prop
  exact hi.fract.const_mul 100

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def periodizedKernelMeasure (d : ℕ) (h : ℝ) : Measure (SpatialCube d) :=
  (sourceKernelMeasure d h).map (wrapSpatial d)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodizedKernelMeasure_isProbability (d : ℕ) (h : ℝ) (hh : 0 < h) :
    IsProbabilityMeasure (periodizedKernelMeasure d h) := by
  let := sourceKernelMeasure_isProbability d h hh
  exact (Measure.isProbabilityMeasure_map_iff (measurable_wrapSpatial d).aemeasurable).mpr
    inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def cubeSpatialShift {d : ℕ} (x : SpatialCube d) : Index d → ℝ
  | none => -(x none : ℝ) / Real.sqrt 2
  | some none => -(x none : ℝ) / Real.sqrt 2
  | some (some i) => -(x (some i) : ℝ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_cubeSpatialShift (d : ℕ) : Continuous (cubeSpatialShift (d := d)) := by
  apply continuous_pi
  intro i
  cases i with
  | none => exact ((continuous_subtype_val.comp (continuous_apply none)).neg).div_const _
  | some i =>
    cases i with
    | none => exact ((continuous_subtype_val.comp (continuous_apply none)).neg).div_const _
    | some i => exact (continuous_subtype_val.comp (continuous_apply (some i))).neg

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cubeSpatialShift_time_zero {d : ℕ} (x : SpatialCube d) :
    cubeSpatialShift x none - cubeSpatialShift x (some none) = 0 := by
  simp [cubeSpatialShift]

variable {d : ℕ} {ι : Type*} [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def sourceRegularizedCurrent (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) : Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q :=
  regularizedCurrent (periodizedKernelMeasure d h) cubeSpatialShift h a κ cR cI v x z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sourceRegularizedCurrent_contDiffAt (h a : ℝ) (hh : 0 < h)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (q : CurrentSpace d)
    (hq : q ∈ currentNonzeroDomain d) :
    ContDiffAt ℝ ∞ (fun y : CurrentSpace d => sourceRegularizedCurrent h a κ cR cI v y.1 y.2) q := by
  let := periodizedKernelMeasure_isProbability d h hh
  exact contDiffAt_regularizedCurrent _ _ (continuous_cubeSpatialShift d) h a κ cR cI v q hq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sourceRegularizedCurrent_divergence_zero (h a : ℝ) (hh : 0 < h)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (q : CurrentSpace d)
    (hq : q ∈ currentNonzeroDomain d) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p => fderiv ℝ
      (fun y : CurrentSpace d => sourceRegularizedCurrent h a κ cR cI v y.1 y.2) q
      (currentDirection p)) b = 0 := by
  let := periodizedKernelMeasure_isProbability d h hh
  exact regularizedCurrent_divergence_zero _ _ (continuous_cubeSpatialShift d) h a κ cR cI v q hq b

end OAI.Analysis.Calculus.Current
end
end WrapFile0365

noncomputable section WrapFile0366
noncomputable section
namespace OAI.Analysis.Calculus.Current

open MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise Topology ComplexOrder
variable {d : ℕ} {ι : Type*} [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : ContinuousENorm (Matrix (Index d) (Index d) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousENorm (Index d → Index d → Quaternion ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_sourceWave_translates (h : ℝ) (hh : 0 < h)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : Integrable
      (fun t => waveCurrent κ cR cI v (x + cubeSpatialShift t) z) (periodizedKernelMeasure d h) := by
  let := periodizedKernelMeasure_isProbability d h hh
  exact integrable_waveCurrent_translate _ _ (continuous_cubeSpatialShift d) κ cR cI v x z hY

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sourceRegularizedCurrent_isHermitian (h a : ℝ) (hh : 0 < h)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : (sourceRegularizedCurrent h a κ cR cI v x z).IsHermitian :=
  regularizedCurrent_isHermitian _ _ h a κ cR cI v x z
    (integrable_sourceWave_translates h hh κ cR cI v x z hY)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sourceRegularizedCurrent_posSemidef (h a : ℝ) (hh : 0 < h)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : (OAI.OLinearAlgebra.Moore.complexify (sourceRegularizedCurrent h a κ cR cI v x z)).PosSemidef :=
  regularizedCurrent_posSemidef _ _ h a κ cR cI v x z hh.le hY
    (integrable_sourceWave_translates h hh κ cR cI v x z hY)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sourceRegularizedCurrent_time_pos (h a : ℝ) (hh : 0 < h) (ha : a ≠ 0)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (hr : fiberDefining (1 / 10) a z ≤ 0) :
    0 < timeComponent (sourceRegularizedCurrent h a κ cR cI v x z) :=
  regularizedCurrent_time_pos _ _ h a κ cR cI v x z hh ha hY hr
    (integrable_sourceWave_translates h hh κ cR cI v x z hY)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sourceRegularizedCurrent_tangent (h a : ℝ) (hh : 0 < h) (ha : a ≠ 0)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (ξ : Index d → OAI.Analysis.Calculus.Quaternion.Q) :
    (∑ b, complexK (phaseRow (ratio z) b) *
      (sourceRegularizedCurrent h a κ cR cI v x z *ᵥ ξ) b) = 0 :=
  regularizedCurrent_tangent _ _ h a κ cR cI v x z ha hY
    (integrable_sourceWave_translates h hh κ cR cI v x z hY) ξ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sourceRegularizedCurrent_background_pairing (h a : ℝ) (hh : 0 < h) (ha : a ≠ 0)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) :
    (backgroundHessian z * sourceRegularizedCurrent h a κ cR cI v x z).trace.re = 0 :=
  regularizedCurrent_background_pairing _ _ h a κ cR cI v x z ha hY
    (integrable_sourceWave_translates h hh κ cR cI v x z hY)

end OAI.Analysis.Calculus.Current
end
end WrapFile0366

noncomputable section WrapFile0392
noncomputable section
namespace OAI.Analysis.PDE.Green

open Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_realCoefficient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n s : ℕ} (e : Fin s → Quaternion ℝ) (p q : Fin n × Fin s)
    {A : E → Matrix (Fin n) (Fin n) (Quaternion ℝ)} {x : E}
    (hA : DifferentiableAt ℝ A x) (v : E) :
    fderiv ℝ (fun y ↦ OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x v =
      OAI.Analysis.Calculus.Quaternion.realCoefficients e (fderiv ℝ A x v) p q := by
  have h := ((realCoefficientCLM e p q).hasFDerivAt.comp x hA.hasFDerivAt).fderiv
  exact congrArg (fun L => L v) h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_quaternionHessian_one {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ) :
    ContDiff ℝ 1 (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hH : ContDiff ℝ 1 (OAI.Analysis.PDE.Dirichlet.realHessian ψ) := by
    apply contDiff_pi.mpr
    intro p
    apply contDiff_pi.mpr
    intro q
    exact (hD.clm_apply contDiff_const).clm_apply contDiff_const
  exact (OAI.Analysis.Calculus.Quaternion.hessianCLM e).contDiff.comp hH

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternion_current_green {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A)
    (hdiv : ∀ x b, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p ↦ fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0)
    {u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hs : HasCompactSupport u) :
    (∫ x, u x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
      -(∫ x, ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient v x q) := by
  have hK (p q : Fin n × Fin s) :
      ContDiff ℝ 1 (fun x ↦ OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (realCoefficientCLM e p q).contDiff.comp hA
  have hd (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (q : Fin n × Fin s) :
      ∑ p, fderiv ℝ (fun y ↦ OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) = 0 := by
    simp_rw [fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
    exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ (hdiv x) q
  have h := real_operator_green (μ := volume) OAI.Analysis.PDE.Dirichlet.coordinateVector
    (fun p q x ↦ OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hs hd
  have he (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) : OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian v x p q :=
    realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian v x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hv.contDiffAt)
  simpa only [he, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.realGradient] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_cofactor_green {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v) (hs : HasCompactSupport u) :
    (∫ x, u x * OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
      -(∫ x, ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient v x q) := by
  have hA : ContDiff ℝ 1 (fun x ↦ OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
    (OAI.OLinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (contDiff_quaternionHessian_one e hψ)
  have h := quaternion_current_green e hA
    (fun x b ↦ OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence e hψ.contDiffAt b) hu hv hs
  simpa only [OAI.OLinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hv.contDiffAt)] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_cofactor_energy_identity {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hs : HasCompactSupport u) :
    (∫ x, (-u x) * OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)) =
      ∫ x, (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x))
        (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)).re := by
  have h := moore_cofactor_green e hψ (hu.of_le (by norm_num)) hu hs
  have he (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient u x q) =
        (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x))
          (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)).re := by
    simp_rw [mul_assoc]
    exact realCoefficients_quadratic _ e (OAI.Analysis.PDE.Dirichlet.realGradient u x)
  simp_rw [he] at h
  simp_rw [neg_mul]
  rw [integral_neg, h, neg_neg]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_cofactor_energy_nonneg {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hs : HasCompactSupport u)
    (hpos : ∀ x, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)).PosSemidef) :
    0 ≤ ∫ x, (-u x) * OAI.OLinearAlgebra.Moore.mooreDifferential n
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  rw [moore_cofactor_energy_identity e hψ hu hs]
  apply integral_nonneg
  intro x
  exact (OAI.OLinearAlgebra.Moore.complexify_posSemidef_iff (OAI.OLinearAlgebra.Moore.mooreCofactor_isHermitian n _)).mp
    (OAI.OLinearAlgebra.Moore.mooreCofactor_posSemidef _ (hpos x)) _

end OAI.Analysis.PDE.Green
end
end WrapFile0392
