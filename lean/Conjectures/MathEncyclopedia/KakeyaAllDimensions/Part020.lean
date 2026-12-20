import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part010
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part012
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part013

noncomputable section WrapFile0376
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def affineDerivative (f : E → ℝ) (e : E) (A : E →L[ℝ] E) (x : E) : ℝ :=
  fderiv ℝ f x (e + A x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_affineDerivative {f : E → ℝ} {m n : WithTop ENat}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (e : E) (A : E →L[ℝ] E) :
    ContDiff ℝ m (affineDerivative f e A) :=
  (hf.fderiv_right hmn).clm_apply (contDiff_const.add A.contDiff)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem directionalDerivative_affineDerivative {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (e : E) (A : E →L[ℝ] E) (v x : E) :
    directionalDerivative (affineDerivative f e A) v x =
      fderiv ℝ f x (A v) + (fderiv ℝ (fderiv ℝ f) x v) (e + A x) := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hX : Differentiable ℝ (fun y : E ↦ e + A y) := (differentiable_const e).add A.differentiable
  unfold directionalDerivative affineDerivative
  rw [fderiv_clm_apply (hD x) (hX x)]
  simp only [fderiv_const_add, ContinuousLinearMap.fderiv, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_affineDerivative {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    (e : E) (A : E →L[ℝ] E) (v w x : E) :
    (fderiv ℝ (fderiv ℝ (affineDerivative f e A)) x v) w =
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v w) (e + A x) +
        (fderiv ℝ (fderiv ℝ f) x v) (A w) +
        (fderiv ℝ (fderiv ℝ f) x w) (A v) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hXf : ContDiff ℝ 2 (affineDerivative f e A) := contDiff_affineDerivative hf (by norm_num) e A
  have hD1 := (hf.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hD2 := ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiable (by norm_num)
  have hP : Differentiable ℝ (fun y ↦ fderiv ℝ (fderiv ℝ f) y w) :=
    hD2.clm_apply (differentiable_const w)
  have hQ : Differentiable ℝ (fun y ↦ fderiv ℝ f y (A w)) :=
    hD1.clm_apply (differentiable_const (A w))
  have hX : Differentiable ℝ (fun y : E ↦ e + A y) := (differentiable_const e).add A.differentiable
  have hfirst : directionalDerivative (affineDerivative f e A) w =
      fun y ↦ fderiv ℝ f y (A w) + (fderiv ℝ (fderiv ℝ f) y w) (e + A y) := by
    funext y
    exact directionalDerivative_affineDerivative hf2 e A w y
  rw [← directionalDerivative_twice hXf v w x, hfirst]
  unfold directionalDerivative
  have hadd : fderiv ℝ (fun y ↦ fderiv ℝ f y (A w) +
      (fderiv ℝ (fderiv ℝ f) y w) (e + A y)) x =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (A w)) x +
        fderiv ℝ (fun y ↦ (fderiv ℝ (fderiv ℝ f) y w) (e + A y)) x :=
    ((hQ x).hasFDerivAt.add ((hP x).clm_apply (hX x)).hasFDerivAt).fderiv
  rw [hadd,
    fderiv_clm_apply (hD1 x) (differentiableAt_const (A w)),
    fderiv_clm_apply (hP x) (hX x),
    fderiv_clm_apply (hD2 x) (differentiableAt_const w)]
  simp only [fderiv_const_add, ContinuousLinearMap.fderiv, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  simp [add_comm, add_left_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_directionalDerivative {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    (e v w x : E) :
    (fderiv ℝ (fderiv ℝ (directionalDerivative f e)) x v) w =
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v w) e := by
  have heq : affineDerivative f e 0 = directionalDerivative f e := by
    funext y
    simp [affineDerivative, directionalDerivative]
  have h := hessian_affineDerivative hf e 0 v w x
  rw [heq] at h
  simpa using h

end Calculus
end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0376

noncomputable section WrapFile0377
open scoped Matrix

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def realMatrixAction {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def realRepresentation {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  fun i j ↦ (star (OAI.Analysis.Calculus.Quaternion.fourSlots i.2) * A i.1 j.1 * OAI.Analysis.Calculus.Quaternion.fourSlots j.2).re

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def slotMatrix (n s : ℕ) (e : Fin s → Q) : Matrix (Fin n) (Fin n × Fin s) Q :=
  fun a j ↦ if a = j.1 then e j.2 else 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def realLift {ι κ : Type*} (H : Matrix ι κ ℝ) : Matrix ι κ Q :=
  H.map (algebraMap ℝ Q)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realLift_apply {ι κ : Type*} (H : Matrix ι κ ℝ) (i : ι) (j : κ) :
    realLift H i j = H i j • (1 : Q) := by
  simp only [realLift, Matrix.map_apply, Algebra.algebraMap_eq_smul_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realLift_mul {ι κ η : Type*} [Fintype κ]
    (H : Matrix ι κ ℝ) (B : Matrix κ η ℝ) : realLift (H * B) = realLift H * realLift B := by
  apply Matrix.ext
  intro i j
  simp only [realLift, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem slotMatrix_mul_apply {n s : ℕ} {ι : Type*} (e : Fin s → Q)
    (B : Matrix (Fin n × Fin s) ι Q) (a : Fin n) (j : ι) :
    (slotMatrix n s e * B) a j = ∑ α, e α * B (a, α) j := by
  classical
  simp [slotMatrix, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mul_starSlot_apply {n s : ℕ} {ι : Type*} (e : Fin s → Q)
    (B : Matrix ι (Fin n × Fin s) Q) (i : ι) (a : Fin n) :
    (B * (slotMatrix n s e)ᴴ) i a = ∑ α, B i (a, α) * star (e α) := by
  classical
  simp [slotMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, apply_ite]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourSlots_right_reconstruction (q : Q) (α : Fin 4) :
    (∑ β, (star (OAI.Analysis.Calculus.Quaternion.fourSlots α) * q * OAI.Analysis.Calculus.Quaternion.fourSlots β).re • star (OAI.Analysis.Calculus.Quaternion.fourSlots β)) =
      star (OAI.Analysis.Calculus.Quaternion.fourSlots α) * q := by
  fin_cases α <;> ext <;> simp [OAI.Analysis.Calculus.Quaternion.fourSlots, Fin.sum_univ_four]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianMap_eq_slotMatrix {n s : ℕ} (e : Fin s → Q)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    OAI.Analysis.Calculus.Quaternion.hessianMap e H = slotMatrix n s e * realLift H * (slotMatrix n s e)ᴴ := by
  classical
  apply Matrix.ext
  intro a b
  rw [mul_starSlot_apply]
  simp_rw [slotMatrix_mul_apply, realLift_apply, mul_smul_comm, mul_one,
    Finset.sum_mul, smul_mul_assoc]
  unfold OAI.Analysis.Calculus.Quaternion.hessianMap
  rw [Finset.sum_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realRepresentation_mul_starSlot {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    realLift (realRepresentation A) * (slotMatrix n 4 OAI.Analysis.Calculus.Quaternion.fourSlots)ᴴ =
      (slotMatrix n 4 OAI.Analysis.Calculus.Quaternion.fourSlots)ᴴ * A := by
  classical
  apply Matrix.ext
  rintro ⟨a, α⟩ b
  rw [mul_starSlot_apply]
  have hr : ((slotMatrix n 4 OAI.Analysis.Calculus.Quaternion.fourSlots)ᴴ * A) (a, α) b = star (OAI.Analysis.Calculus.Quaternion.fourSlots α) * A a b := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, slotMatrix, apply_ite, ite_mul]
  rw [hr]
  simp_rw [realLift_apply, smul_mul_assoc, one_mul]
  exact fourSlots_right_reconstruction (A a b) α

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianMap_mul_realRepresentation {n : ℕ}
    (H : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ)
    (A : Matrix (Fin n) (Fin n) Q) :
    OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (H * realRepresentation A) = OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots H * A := by
  rw [hessianMap_eq_slotMatrix, hessianMap_eq_slotMatrix]
  rw [realLift_mul, Matrix.mul_assoc, Matrix.mul_assoc, realRepresentation_mul_starSlot]
  simp only [Matrix.mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realLift_transpose {ι κ : Type*} (H : Matrix ι κ ℝ) :
    realLift Hᵀ = (realLift H)ᴴ := by
  apply Matrix.ext
  intro i j
  simp [realLift, Matrix.conjTranspose_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianMap_transpose {n s : ℕ} (e : Fin s → Q)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    OAI.Analysis.Calculus.Quaternion.hessianMap e Hᵀ = (OAI.Analysis.Calculus.Quaternion.hessianMap e H)ᴴ := by
  rw [hessianMap_eq_slotMatrix, hessianMap_eq_slotMatrix]
  simp only [realLift_transpose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_toEuclideanCLM_right {n s : ℕ} (f : CoordinateSpace n s → ℝ)
    (B : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) (x : CoordinateSpace n s)
    (i j : Fin n × Fin s) :
    (fderiv ℝ (fderiv ℝ f) x (coordinateVector i))
      (realMatrixAction B (coordinateVector j)) = (realHessian f x * B) i j := by
  classical
  have hB (k : Fin n × Fin s) : (realMatrixAction B (coordinateVector j)) k = B k j := by
    simp [realMatrixAction, coordinateVector, Matrix.mulVec, dotProduct]
  rw [← realHessian_bilinear]
  simp_rw [hB]
  simp [coordinateVector, Matrix.mul_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realHessian_affineDerivative {n s : ℕ} {f : CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 3 f) (e x : CoordinateSpace n s)
    (B : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    realHessian (affineDerivative f e (realMatrixAction B)) x =
      realHessian (directionalDerivative f (e + realMatrixAction B x)) x +
        realHessian f x * B + (realHessian f x * B)ᵀ := by
  apply Matrix.ext
  intro i j
  change (fderiv ℝ (fderiv ℝ (affineDerivative f e (realMatrixAction B))) x
      (coordinateVector i)) (coordinateVector j) =
    (fderiv ℝ (fderiv ℝ (directionalDerivative f (e + realMatrixAction B x))) x
      (coordinateVector i)) (coordinateVector j) +
        (realHessian f x * B) i j + (realHessian f x * B) j i
  rw [hessian_affineDerivative hf, hessian_directionalDerivative hf,
    hessian_toEuclideanCLM_right, hessian_toEuclideanCLM_right]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_affineDerivative {n : ℕ} {f : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) (e x : CoordinateSpace n 4)
    (A : Matrix (Fin n) (Fin n) Q) :
    quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (affineDerivative f e (realMatrixAction (realRepresentation A))) x =
      quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots
        (directionalDerivative f (e + realMatrixAction (realRepresentation A) x)) x +
          quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x * A + Aᴴ * quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x := by
  unfold quaternionHessian
  rw [realHessian_affineDerivative hf, OAI.Analysis.Calculus.Quaternion.hessianMap_add, OAI.Analysis.Calculus.Quaternion.hessianMap_add,
    hessianMap_transpose]
  simp_rw [hessianMap_mul_realRepresentation]
  rw [Matrix.conjTranspose_mul]
  rw [OAI.Analysis.Calculus.Quaternion.hessianMap_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots _ (realHessian_isSymm (hf.of_le (by norm_num)).contDiffAt)]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0377

noncomputable section WrapFile0871
open Filter Set
open scoped Matrix Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_trace_eq_zero_of_skew {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (hA : Aᴴ = -A) : (OAI.OLinearAlgebra.Moore.complexify A).trace.re = 0 := by
  have hdiag (i : Fin n) : (A i i).re = 0 := by
    have h := congrArg (fun B : Matrix (Fin n) (Fin n) Q ↦ (B i i).re) hA
    simp at h
    linarith
  rw [OAI.OLinearAlgebra.Moore.complexify_trace_real]
  simp only [hdiag, Finset.sum_const_zero, mul_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_skew_congruence {n : ℕ} (H A : Matrix (Fin n) (Fin n) Q)
    (hA : Aᴴ = -A) : OAI.OLinearAlgebra.Moore.mooreDifferential n H (Aᴴ * H + H * A) = 0 := by
  have hAt : (Aᴴ)ᴴ = -(Aᴴ) := by
    rw [Matrix.conjTranspose_conjTranspose, hA, neg_neg]
  have h := OAI.OLinearAlgebra.Moore.mooreDifferential_congruence n H Aᴴ
  rw [complexify_trace_eq_zero_of_skew Aᴴ hAt] at h
  simpa only [Matrix.conjTranspose_conjTranspose, zero_mul] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreLinearization_rigid_eq {n : ℕ} {ψ F : CoordinateSpace n 4 → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (e : CoordinateSpace n 4) (A : Matrix (Fin n) (Fin n) Q)
    (hA : Aᴴ = -A) {x : CoordinateSpace n 4} (hF : DifferentiableAt ℝ F x)
    (heq : (fun y ↦ OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) =ᶠ[𝓝 x] F) :
    mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ)
        (affineDerivative ψ e (realMatrixAction (realRepresentation A))) x =
      affineDerivative F e (realMatrixAction (realRepresentation A)) x := by
  have hc : OAI.OLinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x * A + Aᴴ * quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = 0 := by
    simpa only [add_comm] using mooreDifferential_skew_congruence (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) A hA
  unfold mooreLinearization
  rw [quaternionHessian_affineDerivative hψ, add_assoc, OAI.OLinearAlgebra.Moore.mooreDifferential_add, hc, add_zero]
  exact mooreLinearization_directional_eq hψ
    (e + realMatrixAction (realRepresentation A) x) hF heq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreLinearization_rigid_eq_on_open {n : ℕ} {ψ F : CoordinateSpace n 4 → ℝ}
    (hψ : ContDiff ℝ 3 ψ) {Ω : Set (CoordinateSpace n 4)} (hΩ : IsOpen Ω)
    (hF : DifferentiableOn ℝ F Ω)
    (heq : ∀ x ∈ Ω, OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    (e : CoordinateSpace n 4) (A : Matrix (Fin n) (Fin n) Q) (hA : Aᴴ = -A)
    {x : CoordinateSpace n 4} (hx : x ∈ Ω) :
    mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ)
        (affineDerivative ψ e (realMatrixAction (realRepresentation A))) x =
      affineDerivative F e (realMatrixAction (realRepresentation A)) x := by
  apply mooreLinearization_rigid_eq hψ e A hA ((hF x hx).differentiableAt (hΩ.mem_nhds hx))
  filter_upwards [hΩ.mem_nhds hx] with y hy
  exact heq y hy

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0871

noncomputable section WrapFile0378
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion Matrix
open scoped Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def slotLift {n s : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ :=
  fun p q => if p.2 = q.2 then R p.1 q.1 else 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem slotLift_mul_starSlot {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    OAI.Analysis.PDE.Dirichlet.realLift (slotLift (s := s) R) * (OAI.Analysis.PDE.Dirichlet.slotMatrix n s e)ᴴ =
      (OAI.Analysis.PDE.Dirichlet.slotMatrix n s e)ᴴ * OAI.Analysis.PDE.Dirichlet.realLift R := by
  classical
  apply Matrix.ext
  intro p b
  rcases p with ⟨a, α⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, slotLift, OAI.Analysis.PDE.Dirichlet.slotMatrix,
    Matrix.conjTranspose_apply, OAI.Analysis.PDE.Dirichlet.realLift_apply, apply_ite, ite_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianMap_mul_slotLift {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    OAI.Analysis.Calculus.Quaternion.hessianMap e (H * slotLift R) = OAI.Analysis.Calculus.Quaternion.hessianMap e H * OAI.Analysis.PDE.Dirichlet.realLift R := by
  rw [OAI.Analysis.PDE.Dirichlet.hessianMap_eq_slotMatrix, OAI.Analysis.PDE.Dirichlet.hessianMap_eq_slotMatrix]
  rw [OAI.Analysis.PDE.Dirichlet.realLift_mul, Matrix.mul_assoc, Matrix.mul_assoc, slotLift_mul_starSlot]
  simp only [Matrix.mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianMap_slotLift_congruence {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    OAI.Analysis.Calculus.Quaternion.hessianMap e ((slotLift R)ᵀ * H * slotLift R) =
      (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * OAI.Analysis.Calculus.Quaternion.hessianMap e H * OAI.Analysis.PDE.Dirichlet.realLift R := by
  rw [hessianMap_mul_slotLift]
  have he : (slotLift (s := s) R)ᵀ * H = (Hᵀ * slotLift R)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [he, OAI.Analysis.PDE.Dirichlet.hessianMap_transpose, hessianMap_mul_slotLift, Matrix.conjTranspose_mul,
    OAI.Analysis.PDE.Dirichlet.hessianMap_transpose, Matrix.conjTranspose_conjTranspose]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realMatrixAction_coordinateVector {n s : ℕ}
    (Q : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) (i j : Fin n × Fin s) :
    OAI.Analysis.PDE.Dirichlet.realMatrixAction Q (OAI.Analysis.PDE.Dirichlet.coordinateVector j) i = Q i j := by
  simp [OAI.Analysis.PDE.Dirichlet.realMatrixAction, OAI.Analysis.PDE.Dirichlet.coordinateVector, Matrix.mulVec, dotProduct]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realHessian_linear_comp {n s : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 2 f) (Q : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.realHessian (f ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction Q) x = Qᵀ * OAI.Analysis.PDE.Dirichlet.realHessian f (OAI.Analysis.PDE.Dirichlet.realMatrixAction Q x) * Q := by
  apply Matrix.ext
  intro i j
  have hd := congrArg (fun T => T ![OAI.Analysis.PDE.Dirichlet.coordinateVector i, OAI.Analysis.PDE.Dirichlet.coordinateVector j])
    ((OAI.Analysis.PDE.Dirichlet.realMatrixAction Q).iteratedFDeriv_comp_right hf x (i := 2) le_rfl)
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hd
  change (fderiv ℝ (fderiv ℝ (f ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction Q)) x (OAI.Analysis.PDE.Dirichlet.coordinateVector i))
    (OAI.Analysis.PDE.Dirichlet.coordinateVector j) = _
  rw [hd, ← OAI.Analysis.PDE.Dirichlet.realHessian_bilinear]
  simp only [realMatrixAction_coordinateVector, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_slot_comp {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f)
    (R : Matrix (Fin n) (Fin n) ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (f ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R)) x =
      (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x) * OAI.Analysis.PDE.Dirichlet.realLift R := by
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian
  rw [realHessian_linear_comp hf, hessianMap_slotLift_congruence]

end OAI.Analysis.PDE.Concentration
end WrapFile0378

noncomputable section WrapFile0382
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion Matrix
open scoped Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realLift_orthogonal {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R * Rᵀ = 1) : OAI.Analysis.PDE.Dirichlet.realLift R * (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ = 1 := by
  rw [← OAI.Analysis.PDE.Dirichlet.realLift_transpose, ← OAI.Analysis.PDE.Dirichlet.realLift_mul, hR]
  apply Matrix.ext
  intro i j
  simp [OAI.Analysis.PDE.Dirichlet.realLift, Matrix.one_apply, apply_ite]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem orthogonal_conjugate_row_sum {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R * Rᵀ = 1) (M : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (c b : Fin n) :
    (∑ a, R c a • ((OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * M * OAI.Analysis.PDE.Dirichlet.realLift R) a b) = (M * OAI.Analysis.PDE.Dirichlet.realLift R) c b := by
  have h : OAI.Analysis.PDE.Dirichlet.realLift R * ((OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * M * OAI.Analysis.PDE.Dirichlet.realLift R) = M * OAI.Analysis.PDE.Dirichlet.realLift R := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, realLift_orthogonal hR, Matrix.one_mul]
  have he := congrFun (congrFun h c) b
  simpa only [Matrix.mul_apply, OAI.Analysis.PDE.Dirichlet.realLift_apply, smul_mul_assoc, one_mul] using he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def rotatedCurrentDerivative {n s : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (dA : Fin n × Fin s → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (p : Fin n × Fin s) : Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  ∑ c, R c p.1 • ((OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * dA (c, p.2) * OAI.Analysis.PDE.Dirichlet.realLift R)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem strongDivergence_rotatedCurrentDerivative {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R * Rᵀ = 1)
    (dA : Fin n × Fin s → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (b : Fin n) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence e (rotatedCurrentDerivative R dA) b =
      ∑ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e dA j * OAI.Analysis.PDE.Dirichlet.realLift R j b := by
  classical
  unfold OAI.Analysis.Calculus.Quaternion.strongDivergence rotatedCurrentDerivative
  simp only [Matrix.sum_apply, Matrix.smul_apply, Finset.mul_sum]
  calc
    (∑ a, ∑ α, ∑ c, star (e α) *
      (R c a • ((OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * dA (c, α) * OAI.Analysis.PDE.Dirichlet.realLift R) a b)) =
      ∑ α, ∑ c, star (e α) *
        (∑ a, R c a • ((OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * dA (c, α) * OAI.Analysis.PDE.Dirichlet.realLift R) a b) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro α hα
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
    _ = ∑ α, ∑ c, star (e α) * (dA (c, α) * OAI.Analysis.PDE.Dirichlet.realLift R) c b := by
      simp_rw [orthogonal_conjugate_row_sum hR]
    _ = ∑ j, (∑ a, ∑ α, star (e α) * dA (a, α) a j) * OAI.Analysis.PDE.Dirichlet.realLift R j b := by
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      conv_lhs =>
        rw [Finset.sum_comm]
        arg 2
        ext c
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem strongDivergence_rotatedCurrentDerivative_zero {n s : ℕ}
    (e : Fin s → Quaternion ℝ) {R : Matrix (Fin n) (Fin n) ℝ} (hR : R * Rᵀ = 1)
    (dA : Fin n × Fin s → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hdiv : ∀ b, OAI.Analysis.Calculus.Quaternion.strongDivergence e dA b = 0) (b : Fin n) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence e (rotatedCurrentDerivative R dA) b = 0 := by
  rw [strongDivergence_rotatedCurrentDerivative e hR]
  simp_rw [hdiv]
  simp

end OAI.Analysis.PDE.Concentration
end WrapFile0382

noncomputable section WrapFile0380
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion Matrix
open scoped Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem fin_cases_one_f380 {d : ℕ} {β : Sort*} (a : β) (f : Fin (d + 1) → β) :
    Fin.cases a f (1 : Fin (d + 2)) = f 0 := by
  rw [← Fin.succ_zero_eq_one]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def nullRotation (d : ℕ) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
  Fin.cases
    (Fin.cases (Real.sqrt 2)⁻¹ (Fin.cases (Real.sqrt 2)⁻¹ (fun _ => 0)))
    (Fin.cases
      (Fin.cases (-(Real.sqrt 2)⁻¹) (Fin.cases (Real.sqrt 2)⁻¹ (fun _ => 0)))
      (fun i => Fin.cases 0 (Fin.cases 0 (fun j => if i = j then 1 else 0))))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nullRotation_orthogonal (d : ℕ) : nullRotation d * (nullRotation d)ᵀ = 1 := by
  have hs : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  all_goals
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_succ, nullRotation, fin_cases_one_f380, pow_two, Fin.ext_iff] at *
  all_goals try simp only [← Fin.ext_iff]
  all_goals try simp
  all_goals nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem slot_action_apply {n s : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (i : Fin n) (α : Fin s) :
    OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x (i, α) = ∑ j, R i j * x (j, α) := by
  simp [OAI.Analysis.PDE.Dirichlet.realMatrixAction, Matrix.mulVec, dotProduct, slotLift, Fintype.sum_prod_type,
    ite_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nullRotation_action_time {d s : ℕ} (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) s) (α : Fin s) :
    OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x (0, α) =
      (x (0, α) + x (1, α)) / Real.sqrt 2 := by
  rw [slot_action_apply]
  simp [nullRotation, Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nullRotation_action_longitudinal {d s : ℕ} (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) s) (α : Fin s) :
    OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x (1, α) =
      (x (1, α) - x (0, α)) / Real.sqrt 2 := by
  rw [slot_action_apply]
  simp [nullRotation, Fin.sum_univ_succ, fin_cases_one_f380]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nullRotation_action_transverse {d s : ℕ} (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) s)
    (i : Fin d) (α : Fin s) :
    OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x (i.succ.succ, α) = x (i.succ.succ, α) := by
  rw [slot_action_apply]
  simp [nullRotation, Fin.sum_univ_succ]

end OAI.Analysis.PDE.Concentration
end WrapFile0380

noncomputable section WrapFile0383
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion Matrix
open scoped Matrix ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance {n : ℕ} : NormedAddCommGroup (Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (Fin n → Fin n → Quaternion ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance {n : ℕ} : NormedSpace ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (Fin n → Fin n → Quaternion ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance {n : ℕ} : ContinuousSMul ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousSMul ℝ (Fin n → Fin n → Quaternion ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance {n : ℕ} : ContinuousConstSMul ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousConstSMul ℝ (Fin n → Fin n → Quaternion ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def matrixConjugationCLM {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →L[ℝ] Matrix (Fin n) (Fin n) (Quaternion ℝ) where
  toFun M := (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * M * OAI.Analysis.PDE.Dirichlet.realLift R
  map_add' M N := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r M := by simp []
  cont := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ =>
      (continuous_finsetSum _ fun l _ =>
        continuous_const.mul ((continuous_apply k).comp (continuous_apply l))).mul continuous_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem matrixConjugationCLM_apply {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    matrixConjugationCLM R M = (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * M * OAI.Analysis.PDE.Dirichlet.realLift R := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem slot_action_coordinateVector {n s : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n × Fin s) :
    OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) (OAI.Analysis.PDE.Dirichlet.coordinateVector p) =
      ∑ c, R c p.1 • OAI.Analysis.PDE.Dirichlet.coordinateVector (c, p.2) := by
  ext q
  change OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) (OAI.Analysis.PDE.Dirichlet.coordinateVector p) q = _
  rw [realMatrixAction_coordinateVector]
  by_cases h : q.2 = p.2
  all_goals simp [slotLift, OAI.Analysis.PDE.Dirichlet.coordinateVector, Pi.single_apply, Prod.ext_iff, h]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def rotatedCurrent {n s : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  matrixConjugationCLM R ∘ A ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem rotatedCurrent_apply {n s : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    rotatedCurrent R A x = (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * A (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x) * OAI.Analysis.PDE.Dirichlet.realLift R :=
  matrixConjugationCLM_apply R _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_rotatedCurrent {n s : ℕ} {N : ℕ∞ω} (R : Matrix (Fin n) (Fin n) ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s}
    (hA : ContDiffAt ℝ N A (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x)) :
    ContDiffAt ℝ N (rotatedCurrent R A) x :=
  (matrixConjugationCLM R).contDiff.contDiffAt.comp x
    (hA.comp x (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R)).contDiff.contDiffAt)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_rotatedCurrent_coordinate {n s : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s}
    (hA : DifferentiableAt ℝ A (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x)) (p : Fin n × Fin s) :
    fderiv ℝ (rotatedCurrent R A) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) =
      rotatedCurrentDerivative R
        (fun q => fderiv ℝ A (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x) (OAI.Analysis.PDE.Dirichlet.coordinateVector q)) p := by
  have hd := (matrixConjugationCLM R).hasFDerivAt.comp x
    (hA.hasFDerivAt.comp x (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R)).hasFDerivAt)
  have hderiv : fderiv ℝ (rotatedCurrent R A) x =
      (matrixConjugationCLM R).comp
        ((fderiv ℝ A (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x)).comp (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R))) :=
    hd.fderiv
  rw [hderiv]
  simp only [ContinuousLinearMap.comp_apply, slot_action_coordinateVector, map_sum,
    map_smul, matrixConjugationCLM_apply, rotatedCurrentDerivative]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem rotatedCurrent_strongDivergence_zero {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R * Rᵀ = 1)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s}
    (hA : DifferentiableAt ℝ A (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x))
    (hdiv : ∀ b, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p => fderiv ℝ A (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x) (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0)
    (b : Fin n) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ (rotatedCurrent R A) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0 := by
  simp_rw [fderiv_rotatedCurrent_coordinate R hA]
  exact strongDivergence_rotatedCurrentDerivative_zero e hR _ hdiv b

end OAI.Analysis.PDE.Concentration
end
end WrapFile0383

noncomputable section WrapFile0379
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
open scoped Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_comp_linear_on
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : F → ℝ} {U : Set F} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {x : E} (hx : L x ∈ U) (v w : E) :
    (fderiv ℝ (fderiv ℝ (f ∘ L)) x v) w =
      (fderiv ℝ (fderiv ℝ f) (L x) (L v)) (L w) := by
  have hpre : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hpre.uniqueDiffOn hx
    (i := 2) le_rfl
  rw [iteratedFDerivWithin_of_isOpen 2 hpre hx,
    iteratedFDerivWithin_of_isOpen 2 hU hx] at h
  have he := congrArg (fun T => T ![v, w]) h
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realHessian_linear_comp_on {n s : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (Q : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (hx : OAI.Analysis.PDE.Dirichlet.realMatrixAction Q x ∈ U) :
    OAI.Analysis.PDE.Dirichlet.realHessian (f ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction Q) x =
      Qᵀ * OAI.Analysis.PDE.Dirichlet.realHessian f (OAI.Analysis.PDE.Dirichlet.realMatrixAction Q x) * Q := by
  apply Matrix.ext
  intro i j
  change (fderiv ℝ (fderiv ℝ (f ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction Q)) x (OAI.Analysis.PDE.Dirichlet.coordinateVector i))
    (OAI.Analysis.PDE.Dirichlet.coordinateVector j) = _
  rw [second_fderiv_comp_linear_on (OAI.Analysis.PDE.Dirichlet.realMatrixAction Q) hU hf hx,
    ← OAI.Analysis.PDE.Dirichlet.realHessian_bilinear]
  simp only [realMatrixAction_coordinateVector, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_slot_comp_on {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (R : Matrix (Fin n) (Fin n) ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hx : OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x ∈ U) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (f ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R)) x =
      (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x) * OAI.Analysis.PDE.Dirichlet.realLift R := by
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian
  rw [realHessian_linear_comp_on hU hf _ _ hx, hessianMap_slotLift_congruence]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0379

noncomputable section WrapFile0436
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped Matrix ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternion_re_sum {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternion_re_mul_comm (a b : Quaternion ℝ) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionRealTrace_outer {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (g : Fin n → Quaternion ℝ) :
    (∑ i, ((C * OAI.Analysis.Calculus.Quaternion.outer g) i i).re) = (quaternionForm C g).re := by
  simp only [Matrix.mul_apply, OAI.Analysis.Calculus.Quaternion.outer, quaternionForm, quaternion_re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simpa only [mul_assoc] using quaternion_re_mul_comm (C i j * g j) (star (g i))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_outer_pos {n : ℕ}
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (g : Fin n → Quaternion ℝ)
    (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < OAI.OLinearAlgebra.Moore.mooreDet n A) (hg : g ≠ 0) :
    0 < OAI.OLinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer g) := by
  have hC := OAI.OLinearAlgebra.Moore.complexify_inverse_posDef n A C hA hAC
  have hq := (OAI.OLinearAlgebra.Moore.complexify_posDef_iff (OAI.OLinearAlgebra.Moore.isHermitian_of_complexify hC.isHermitian)).mp hC g hg
  rw [OAI.OLinearAlgebra.Moore.mooreDifferential_inverse n A (OAI.Analysis.Calculus.Quaternion.outer g) C (OAI.OLinearAlgebra.Moore.isHermitian_of_complexify hA.isHermitian)
    (OAI.Analysis.Calculus.Quaternion.outer_isHermitian g) hAC hCA, quaternionRealTrace_outer]
  exact mul_pos hdet hq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_principalSymbol_pos {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : Function.Injective (OAI.Analysis.Calculus.Quaternion.gradientMap (m := Fin n) e))
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < OAI.OLinearAlgebra.Moore.mooreDet n A) (ξ : Fin n × Fin s → ℝ) (hξ : ξ ≠ 0) :
    0 < OAI.OLinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.hessianMap e (fun i j ↦ ξ i * ξ j)) := by
  rw [OAI.Analysis.Calculus.Quaternion.hessianMap_rankOne]
  apply mooreDifferential_outer_pos A C _ hA hAC hCA hdet
  intro hg
  apply hξ
  apply he
  rw [hg]
  funext a
  simp [OAI.Analysis.Calculus.Quaternion.gradientMap]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_fourSlot_principalSymbol_pos {n : ℕ}
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < OAI.OLinearAlgebra.Moore.mooreDet n A) (ξ : Fin n × Fin 4 → ℝ) (hξ : ξ ≠ 0) :
    0 < OAI.OLinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j ↦ ξ i * ξ j)) :=
  moore_principalSymbol_pos OAI.Analysis.Calculus.Quaternion.fourSlots OAI.Analysis.Calculus.Quaternion.gradientMap_fourSlots_injective A C hA hAC hCA hdet ξ hξ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_threeSlot_principalSymbol_pos {n : ℕ}
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < OAI.OLinearAlgebra.Moore.mooreDet n A) (ξ : Fin n × Fin 3 → ℝ) (hξ : ξ ≠ 0) :
    0 < OAI.OLinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.threeSlots (fun i j ↦ ξ i * ξ j)) :=
  moore_principalSymbol_pos OAI.Analysis.Calculus.Quaternion.threeSlots OAI.Analysis.Calculus.Quaternion.gradientMap_threeSlots_injective A C hA hAC hCA hdet ξ hξ

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0436

noncomputable section WrapFile0868
open scoped Matrix RealInnerProductSpace

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realRepresentation_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    realRepresentation Aᴴ = (realRepresentation A)ᵀ := by
  ext i j
  change (star (OAI.Analysis.Calculus.Quaternion.fourSlots i.2) * star (A j.1 i.1) * OAI.Analysis.Calculus.Quaternion.fourSlots j.2).re =
    (star (OAI.Analysis.Calculus.Quaternion.fourSlots j.2) * A j.1 i.1 * OAI.Analysis.Calculus.Quaternion.fourSlots i.2).re
  rw [← Quaternion.re_star (star (OAI.Analysis.Calculus.Quaternion.fourSlots j.2) * A j.1 i.1 * OAI.Analysis.Calculus.Quaternion.fourSlots i.2)]
  simp only [star_mul, star_star, mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realRepresentation_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    realRepresentation (-A) = -realRepresentation A := by
  ext i j
  simp [realRepresentation]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realRepresentation_skew {n : ℕ} {A : Matrix (Fin n) (Fin n) Q}
    (hA : Aᴴ = -A) : (realRepresentation A)ᵀ = -realRepresentation A := by
  rw [← realRepresentation_conjTranspose, hA, realRepresentation_neg]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem slotMatrix_mul_realRepresentation {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    slotMatrix n 4 OAI.Analysis.Calculus.Quaternion.fourSlots * realLift (realRepresentation A) =
      A * slotMatrix n 4 OAI.Analysis.Calculus.Quaternion.fourSlots := by
  have h := congrArg Matrix.conjTranspose (realRepresentation_mul_starSlot Aᴴ)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, ← realLift_transpose,
    realRepresentation_conjTranspose, Matrix.transpose_transpose] at h
  exact h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def realVectorLift {ι : Type*} (x : ι → ℝ) : ι → Q := fun i ↦ algebraMap ℝ Q (x i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gradientMap_eq_slot_action {n : ℕ} (x : Fin n × Fin 4 → ℝ) :
    OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots x = slotMatrix n 4 OAI.Analysis.Calculus.Quaternion.fourSlots *ᵥ realVectorLift x := by
  funext i
  simp [OAI.Analysis.Calculus.Quaternion.gradientMap, slotMatrix, realVectorLift, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro α _
  change x (i, α) • OAI.Analysis.Calculus.Quaternion.fourSlots α = OAI.Analysis.Calculus.Quaternion.fourSlots α * algebraMap ℝ Q (x (i, α))
  rw [Algebra.smul_def]
  exact Algebra.commutes (x (i, α)) (OAI.Analysis.Calculus.Quaternion.fourSlots α)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realVectorLift_action {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    realVectorLift (realMatrixAction B x) = realLift B *ᵥ realVectorLift x := by
  funext i
  have hi := congrFun (Matrix.ofLp_toEuclideanCLM B x) i
  change algebraMap ℝ Q ((realMatrixAction B x) i) = _
  rw [show (realMatrixAction B x) i = (B *ᵥ x) i from hi]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, realLift, Matrix.map_apply,
    realVectorLift]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gradientMap_realMatrixAction {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (x : CoordinateSpace n 4) :
    OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (realMatrixAction (realRepresentation A) x) =
      A *ᵥ OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots x := by
  rw [gradientMap_eq_slot_action, realVectorLift_action,
    Matrix.mulVec_mulVec, slotMatrix_mul_realRepresentation,
    ← Matrix.mulVec_mulVec, ← gradientMap_eq_slot_action]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionPairing_gradient_re {n : ℕ} (x y : CoordinateSpace n 4) :
    (quaternionPairing (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots x) (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots y)).re =
      ⟪x, y⟫ := by
  rw [quaternionPairing, quaternion_re_sum]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    Fin.sum_univ_four]
  apply Finset.sum_congr rfl
  intro i _
  simp [OAI.Analysis.Calculus.Quaternion.gradientMap_fourSlots]
  ; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionPairing_gradient_self {n : ℕ} (x : CoordinateSpace n 4) :
    quaternionPairing (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots x) (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots x) =
      ‖x‖ ^ 2 • (1 : Q) := by
  let q := quaternionPairing (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots x) (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots x)
  have hs : star q = q := star_quaternionPairing _ _
  have hI : q.imI = 0 := by
    have h := congrArg (fun a : Q ↦ a.imI) hs
    change -q.imI = q.imI at h
    linarith
  have hJ : q.imJ = 0 := by
    have h := congrArg (fun a : Q ↦ a.imJ) hs
    change -q.imJ = q.imJ at h
    linarith
  have hK : q.imK = 0 := by
    have h := congrArg (fun a : Q ↦ a.imK) hs
    change -q.imK = q.imK at h
    linarith
  have hR : q.re = ‖x‖ ^ 2 := by
    dsimp only [q]
    rw [quaternionPairing_gradient_re, real_inner_self_eq_norm_sq]
  change q = _
  ext <;> simp [hR, hI, hJ, hK]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realMatrixAction_skew {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : Bᵀ = -B) (x y : EuclideanSpace ℝ ι) :
    ⟪x, realMatrixAction B y⟫ = -⟪realMatrixAction B x, y⟫ := by
  have hswap : ⟪realMatrixAction B x, y⟫ = ⟪y, realMatrixAction B x⟫ := real_inner_comm _ _
  rw [hswap]
  simp only [realMatrixAction, Matrix.inner_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hij := congrFun (congrFun hB i) j
  change B j i = -B i j at hij
  rw [hij]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_quaternionic_rotation {n : ℕ} (ν v : CoordinateSpace n 4)
    (hν : ‖ν‖ = 1) (hv : ⟪ν, v⟫ = 0) :
    ∃ A : Matrix (Fin n) (Fin n) Q, Aᴴ = -A ∧
      realMatrixAction (realRepresentation A) ν = v := by
  let qν := OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots ν
  let qv := OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v
  have ht : (quaternionPairing qν qv).re = 0 := by
    dsimp only [qν, qv]
    rw [quaternionPairing_gradient_re, hv]
  have hu : quaternionPairing qν qν = 1 := by
    dsimp only [qν]
    rw [quaternionPairing_gradient_self, hν]
    simp
  refine ⟨rigidMotionMatrix qν qv, rigidMotionMatrix_skew qν qv ht, ?_⟩
  have hh : OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots
      (realMatrixAction (realRepresentation (rigidMotionMatrix qν qv)) ν) =
      OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v := by
    rw [gradientMap_realMatrixAction, rigidMotionMatrix_normal qν qv hu ht]
  have heq := OAI.Analysis.Calculus.Quaternion.gradientMap_fourSlots_injective hh
  ext i
  exact congrFun heq i

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0868

noncomputable section WrapFile0437
open Set Metric
open scoped Matrix ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_positive_quadratic_lower
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (hsphere : (sphere (0 : E) 1).Nonempty) (q : X → E → ℝ)
    (hq : ContinuousOn (fun p : X × E ↦ q p.1 p.2) (K ×ˢ sphere 0 1))
    (hpos : ∀ x ∈ K, ∀ v ≠ 0, 0 < q x v)
    (hscale : ∀ x ∈ K, ∀ (r : ℝ) v, q x (r • v) = r ^ 2 * q x v) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ q x v := by
  obtain ⟨p, hp, hmin⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_isMinOn
    (hKne.prod hsphere) hq
  have hpnorm : ‖p.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hp.2
  have hpne : p.2 ≠ 0 := by intro h; simp [h] at hpnorm
  refine ⟨q p.1 p.2, hpos p.1 hp.1 p.2 hpne, ?_⟩
  intro x hx v
  by_cases hv : v = 0
  · subst v
    have hz := hscale x hx 0 (0 : E)
    simpa using hz.ge
  · let u : E := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hv]
    have hvu : ‖v‖ • u = v := by simp [u, smul_smul, norm_ne_zero_iff.mpr hv]
    have hqu : q p.1 p.2 ≤ q x u :=
      hmin (show (x, u) ∈ K ×ˢ sphere 0 1 from
        ⟨hx, by simpa only [mem_sphere, dist_zero_right] using hu⟩)
    calc
      q p.1 p.2 * ‖v‖ ^ 2 ≤ q x u * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hqu (sq_nonneg _)
      _ = q x (‖v‖ • u) := (mul_comm _ _).trans (hscale x hx ‖v‖ u).symm
      _ = q x v := by rw [hvu]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_quadratic_upper
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (hsphere : (sphere (0 : E) 1).Nonempty) (q : X → E → ℝ)
    (hq : ContinuousOn (fun p : X × E ↦ q p.1 p.2) (K ×ˢ sphere 0 1))
    (hscale : ∀ x ∈ K, ∀ (r : ℝ) v, q x (r • v) = r ^ 2 * q x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ v, q x v ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨p, hp, hmax⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_isMaxOn
    (hKne.prod hsphere) hq
  refine ⟨|q p.1 p.2| + 1, by positivity, ?_⟩
  intro x hx v
  by_cases hv : v = 0
  · subst v
    have hz := hscale x hx 0 (0 : E)
    simpa using hz.le
  · let u : E := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hv]
    have hvu : ‖v‖ • u = v := by simp [u, smul_smul, norm_ne_zero_iff.mpr hv]
    have hqu : q x u ≤ |q p.1 p.2| + 1 :=
      (hmax (show (x, u) ∈ K ×ˢ sphere 0 1 from
        ⟨hx, by simpa only [mem_sphere, dist_zero_right] using hu⟩)).trans
        ((le_abs_self _).trans (by linarith))
    calc
      q x v = q x (‖v‖ • u) := by rw [hvu]
      _ = ‖v‖ ^ 2 * q x u := hscale x hx ‖v‖ u
      _ ≤ ‖v‖ ^ 2 * (|q p.1 p.2| + 1) := mul_le_mul_of_nonneg_left hqu (sq_nonneg _)
      _ = (|q p.1 p.2| + 1) * ‖v‖ ^ 2 := mul_comm _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def inversePrincipalSymbol {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (ξ : CoordinateSpace n s) : ℝ :=
  (quaternionForm C (OAI.Analysis.Calculus.Quaternion.gradientMap e ξ)).re

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gradientMap_real_smul {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (r : ℝ) (ξ : CoordinateSpace n s) :
    OAI.Analysis.Calculus.Quaternion.gradientMap e (r • ξ) = r • OAI.Analysis.Calculus.Quaternion.gradientMap e ξ := by
  funext a
  simp [OAI.Analysis.Calculus.Quaternion.gradientMap, Finset.smul_sum, smul_smul, PiLp.smul_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionForm_smul_vector {n : ℕ} (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (r : ℝ) (g : Fin n → Quaternion ℝ) :
    quaternionForm C (r • g) = r ^ 2 • quaternionForm C g := by
  simp [quaternionForm, Pi.smul_apply, smul_smul, Finset.smul_sum, pow_two]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inversePrincipalSymbol_smul {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (r : ℝ) (ξ : CoordinateSpace n s) :
    inversePrincipalSymbol e C (r • ξ) = r ^ 2 * inversePrincipalSymbol e C ξ := by
  simp only [inversePrincipalSymbol, gradientMap_real_smul, quaternionForm_smul_vector]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_inversePrincipalSymbol {n s : ℕ} (e : Fin s → Quaternion ℝ) :
    Continuous (fun p : Matrix (Fin n) (Fin n) (Quaternion ℝ) × CoordinateSpace n s ↦
      inversePrincipalSymbol e p.1 p.2) := by
  unfold inversePrincipalSymbol quaternionForm OAI.Analysis.Calculus.Quaternion.gradientMap
  apply Quaternion.continuous_re.comp
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inversePrincipalSymbol_pos {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : Function.Injective (OAI.Analysis.Calculus.Quaternion.gradientMap (m := Fin n) e))
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : (OAI.OLinearAlgebra.Moore.complexify C).PosDef)
    (ξ : CoordinateSpace n s) (hξ : ξ ≠ 0) : 0 < inversePrincipalSymbol e C ξ := by
  apply (OAI.OLinearAlgebra.Moore.complexify_posDef_iff (OAI.OLinearAlgebra.Moore.isHermitian_of_complexify hC.isHermitian)).mp hC
  intro hg
  have hzero : OAI.Analysis.Calculus.Quaternion.gradientMap e (0 : Fin n × Fin s → ℝ) = 0 := by
    funext a
    simp [OAI.Analysis.Calculus.Quaternion.gradientMap]
  have hfun : (ξ : Fin n × Fin s → ℝ) = 0 := he (hg.trans hzero.symm)
  exact hξ (by ext i; exact congrFun hfun i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inversePrincipalSymbol_eq_trace {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (ξ : CoordinateSpace n s) :
    inversePrincipalSymbol e C ξ =
      ∑ i, ((C * OAI.Analysis.Calculus.Quaternion.hessianMap e (fun i j ↦ ξ i * ξ j)) i i).re := by
  rw [OAI.Analysis.Calculus.Quaternion.hessianMap_rankOne, quaternionRealTrace_outer]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourSlot_unitSphere_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (sphere (0 : CoordinateSpace n 4) 1).Nonempty := by
  let i : Fin n × Fin 4 := (⟨0, by omega⟩, 0)
  refine ⟨coordinateVector i, ?_⟩
  simp [coordinateVector]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_inversePrincipalSymbol_field {X : Type*} [TopologicalSpace X]
    {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (C : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : Continuous C) :
    Continuous (fun p : X × CoordinateSpace n s ↦ inversePrincipalSymbol e (C p.1) p.2) := by
  unfold inversePrincipalSymbol quaternionForm OAI.Analysis.Calculus.Quaternion.gradientMap
  apply Quaternion.continuous_re.comp
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inversePrincipalSymbol_uniform_bound {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 1 ≤ n) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (C : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : Continuous C)
    (hpos : ∀ x ∈ K, (OAI.OLinearAlgebra.Moore.complexify (C x)).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ ξ : CoordinateSpace n 4,
      c * ‖ξ‖ ^ 2 ≤ inversePrincipalSymbol OAI.Analysis.Calculus.Quaternion.fourSlots (C x) ξ := by
  let q : X → CoordinateSpace n 4 → ℝ := fun x ξ ↦ inversePrincipalSymbol OAI.Analysis.Calculus.Quaternion.fourSlots (C x) ξ
  have hq : ContinuousOn (fun p : X × CoordinateSpace n 4 ↦ q p.1 p.2)
      (K ×ˢ sphere 0 1) := (continuous_inversePrincipalSymbol_field OAI.Analysis.Calculus.Quaternion.fourSlots C hC).continuousOn
  have hp : ∀ x ∈ K, ∀ ξ ≠ 0, 0 < q x ξ := by
    intro x hx ξ hξ
    exact inversePrincipalSymbol_pos OAI.Analysis.Calculus.Quaternion.fourSlots OAI.Analysis.Calculus.Quaternion.gradientMap_fourSlots_injective (C x) (hpos x hx) ξ hξ
  have hs : ∀ x ∈ K, ∀ (r : ℝ) ξ, q x (r • ξ) = r ^ 2 * q x ξ := by
    intro x hx r ξ
    exact inversePrincipalSymbol_smul OAI.Analysis.Calculus.Quaternion.fourSlots (C x) r ξ
  exact uniform_positive_quadratic_lower hK hKne (fourSlot_unitSphere_nonempty hn) q hq hp hs

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inversePrincipalSymbol_uniform_upper_bound {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 1 ≤ n) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (C : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : Continuous C) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ K, ∀ ξ : CoordinateSpace n 4,
      inversePrincipalSymbol OAI.Analysis.Calculus.Quaternion.fourSlots (C x) ξ ≤ b * ‖ξ‖ ^ 2 := by
  let q : X → CoordinateSpace n 4 → ℝ := fun x ξ ↦ inversePrincipalSymbol OAI.Analysis.Calculus.Quaternion.fourSlots (C x) ξ
  have hq : ContinuousOn (fun p : X × CoordinateSpace n 4 ↦ q p.1 p.2)
      (K ×ˢ sphere 0 1) := (continuous_inversePrincipalSymbol_field OAI.Analysis.Calculus.Quaternion.fourSlots C hC).continuousOn
  have hs : ∀ x ∈ K, ∀ (r : ℝ) ξ, q x (r • ξ) = r ^ 2 * q x ξ := by
    intro x hx r ξ
    exact inversePrincipalSymbol_smul OAI.Analysis.Calculus.Quaternion.fourSlots (C x) r ξ
  exact uniform_quadratic_upper hK hKne (fourSlot_unitSphere_nonempty hn) q hq hs

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inversePrincipalSymbol_uniform_lower {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 1 ≤ n) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (C : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : Continuous C)
    (hpos : ∀ x ∈ K, (OAI.OLinearAlgebra.Moore.complexify (C x)).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ ξ : CoordinateSpace n 4,
      c * ‖ξ‖ ^ 2 ≤ ∑ i, ((C x * OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j ↦ ξ i * ξ j)) i i).re := by
  obtain ⟨c, hcpos, hc⟩ := inversePrincipalSymbol_uniform_bound hn hK hKne C hC hpos
  refine ⟨c, hcpos, ?_⟩
  intro x hx ξ
  simpa only [inversePrincipalSymbol_eq_trace] using hc x hx ξ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inversePrincipalSymbol_uniform_elliptic {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 1 ≤ n) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (C : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : Continuous C)
    (hpos : ∀ x ∈ K, (OAI.OLinearAlgebra.Moore.complexify (C x)).PosDef) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x ∈ K, ∀ ξ : CoordinateSpace n 4,
      a * ‖ξ‖ ^ 2 ≤ ∑ i, ((C x * OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j ↦ ξ i * ξ j)) i i).re ∧
      (∑ i, ((C x * OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j ↦ ξ i * ξ j)) i i).re) ≤ b * ‖ξ‖ ^ 2 := by
  obtain ⟨a, ha, hal⟩ := inversePrincipalSymbol_uniform_bound hn hK hKne C hC hpos
  obtain ⟨b, hb, hbu⟩ := inversePrincipalSymbol_uniform_upper_bound hn hK hKne C hC
  refine ⟨a, b, ha, hb, ?_⟩
  intro x hx ξ
  simpa only [inversePrincipalSymbol_eq_trace] using And.intro (hal x hx ξ) (hbu x hx ξ)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0437

noncomputable section WrapFile0344
noncomputable section
namespace OAI.Analysis.Calculus.Current

open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev CurrentSpace (d : ℕ) := (Index d → ℝ) × (Index d → ℂ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def currentDirection {d : ℕ} (p : Index d × Fin 3) : CurrentSpace d :=
  ![(Pi.single p.1 1, 0), (0, Pi.single p.1 1), (0, Pi.single p.1 Complex.I)] p.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem deriv_affineLine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (v : E) :
    deriv (fun t : ℝ => f (x + t • v)) 0 = fderiv ℝ f x v := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hF : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  exact (hF.comp_hasDerivAt 0 hline).deriv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_matrix_entry {E m : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] {A : E → Matrix m m (Quaternion ℝ)} {x : E}
    (hA : DifferentiableAt ℝ A x) (v : E) (a b : m) :
    fderiv ℝ (fun y => A y a b) x v = (fderiv ℝ A x v) a b := by
  have h₁ := (hasFDerivAt_pi'.mp hA.hasFDerivAt) a
  have h₂ := (hasFDerivAt_pi'.mp h₁) b
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] using!
    congrArg (fun L => L v) h₂.fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiableAt_matrix_entry {E m : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] {A : E → Matrix m m (Quaternion ℝ)} {x : E}
    (hA : DifferentiableAt ℝ A x) (a b : m) :
    DifferentiableAt ℝ (fun y => A y a b) x :=
  ((hasFDerivAt_pi'.mp ((hasFDerivAt_pi'.mp hA.hasFDerivAt) a)) b).differentiableAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_currentDirection {d : ℕ}
    {A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) (Quaternion ℝ)}
    {x : Index d → ℝ} {z : Index d → ℂ}
    (hA : DifferentiableAt ℝ (fun p : CurrentSpace d => A p.1 p.2) (x, z))
    (p : Index d × Fin 3) :
    fderiv ℝ (fun q : CurrentSpace d => A q.1 q.2) (x, z) (currentDirection p) =
      threeSlotMatrixDerivative A x z p := by
  apply Matrix.ext
  intro a b
  rw [← fderiv_matrix_entry hA]
  have he := differentiableAt_matrix_entry hA a b
  have hd := (deriv_affineLine he (currentDirection p)).symm
  obtain ⟨c, α⟩ := p
  fin_cases α
  all_goals
    convert hd using 1
    apply congrArg (fun f : ℝ → Quaternion ℝ => deriv f 0)
    funext t
    congr 1 ; ext i ;
      simp [currentDirection]

end OAI.Analysis.Calculus.Current
end
end WrapFile0344

noncomputable section WrapFile0381
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def nullIndexEquiv (d : ℕ) : Fin (d + 2) ≃ OAI.Analysis.Calculus.Current.Index d :=
  (finSuccEquiv (d + 1)).trans (Equiv.optionCongr (finSuccEquiv d))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem nullIndexEquiv_zero (d : ℕ) : nullIndexEquiv d 0 = none := by
  simp [nullIndexEquiv]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem nullIndexEquiv_one (d : ℕ) : nullIndexEquiv d 1 = some none := by
  change (Equiv.optionCongr (finSuccEquiv d)) (some 0) = some none
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem nullIndexEquiv_transverse (d : ℕ) (i : Fin d) :
    nullIndexEquiv d i.succ.succ = some (some i) := by
  simp [nullIndexEquiv]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def nullCoordinateProjection (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 →L[ℝ] OAI.Analysis.Calculus.Current.CurrentSpace d :=
  (ContinuousLinearMap.pi fun i => EuclideanSpace.proj ((nullIndexEquiv d).symm i, 0)).prod
    (ContinuousLinearMap.pi fun i =>
      Complex.ofRealCLM.comp (EuclideanSpace.proj ((nullIndexEquiv d).symm i, 1)) +
        Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj ((nullIndexEquiv d).symm i, 2)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nullCoordinateProjection_real (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (i : OAI.Analysis.Calculus.Current.Index d) :
    (nullCoordinateProjection d x).1 i = x ((nullIndexEquiv d).symm i, 0) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nullCoordinateProjection_imaginary (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (i : OAI.Analysis.Calculus.Current.Index d) :
    (nullCoordinateProjection d x).2 i =
      (x ((nullIndexEquiv d).symm i, 1) : ℂ) +
        Complex.I * (x ((nullIndexEquiv d).symm i, 2) : ℂ) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nullCoordinateProjection_coordinateVector (d : ℕ) (i : Fin (d + 2)) (α : Fin 3) :
    nullCoordinateProjection d (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, α)) =
      OAI.Analysis.Calculus.Current.currentDirection (nullIndexEquiv d i, α) := by
  apply Prod.ext
  · funext j
    rw [nullCoordinateProjection_real]
    fin_cases α <;> simp [OAI.Analysis.Calculus.Current.currentDirection, OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply,
      Pi.single_apply, Prod.ext_iff, Equiv.symm_apply_eq]
  · funext j
    rw [nullCoordinateProjection_imaginary]
    fin_cases α <;> simp [OAI.Analysis.Calculus.Current.currentDirection, OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply,
      Pi.single_apply, Prod.ext_iff, Equiv.symm_apply_eq, apply_ite]
    tauto

end OAI.Analysis.PDE.Concentration
end
end WrapFile0381

noncomputable section WrapFile0384
noncomputable section
open scoped ContDiff
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def nullMatrixReindex (d : ℕ) : (OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) →L[ℝ]
    (Fin (d + 2) → Fin (d + 2) → Quaternion ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj (nullIndexEquiv d j) : (OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) →L[ℝ] Quaternion ℝ).comp
      (ContinuousLinearMap.proj (nullIndexEquiv d i) :
        (OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) →L[ℝ] (OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem nullMatrixReindex_apply (d : ℕ) (M : OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ)
    (i j : Fin (d + 2)) : nullMatrixReindex d M i j = M (nullIndexEquiv d i) (nullIndexEquiv d j) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def nullIndexedCurrent {d : ℕ} (A : OAI.Analysis.Calculus.Current.CurrentSpace d → OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Fin (d + 2) → Fin (d + 2) → Quaternion ℝ :=
  nullMatrixReindex d ∘ A ∘ nullCoordinateProjection d

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_nullIndexedCurrent {d : ℕ} {N : ℕ∞ω}
    {A : OAI.Analysis.Calculus.Current.CurrentSpace d → OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3}
    (hA : ContDiffAt ℝ N A (nullCoordinateProjection d x)) :
    ContDiffAt ℝ N (nullIndexedCurrent A) x :=
  (nullMatrixReindex d).contDiff.contDiffAt.comp x
    (hA.comp x (nullCoordinateProjection d).contDiff.contDiffAt)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_nullIndexedCurrent_coordinate {d : ℕ}
    {A : OAI.Analysis.Calculus.Current.CurrentSpace d → OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3}
    (hA : DifferentiableAt ℝ A (nullCoordinateProjection d x)) (i : Fin (d + 2)) (α : Fin 3) :
    fderiv ℝ (nullIndexedCurrent A) x (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, α)) =
      nullMatrixReindex d (fderiv ℝ A (nullCoordinateProjection d x)
        (OAI.Analysis.Calculus.Current.currentDirection (nullIndexEquiv d i, α))) := by
  have hd := (nullMatrixReindex d).hasFDerivAt.comp x
    (hA.hasFDerivAt.comp x (nullCoordinateProjection d).hasFDerivAt)
  have he : fderiv ℝ (nullIndexedCurrent A) x =
      (nullMatrixReindex d).comp ((fderiv ℝ A (nullCoordinateProjection d x)).comp
        (nullCoordinateProjection d)) := hd.fderiv
  rw [he]
  simp only [ContinuousLinearMap.comp_apply, nullCoordinateProjection_coordinateVector]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem strongDivergence_nullMatrixReindex (d : ℕ) (e : Fin 3 → Quaternion ℝ)
    (D : OAI.Analysis.Calculus.Current.Index d × Fin 3 → OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) (b : Fin (d + 2)) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p : Fin (d + 2) × Fin 3 =>
      nullMatrixReindex d (D (nullIndexEquiv d p.1, p.2))) b =
        OAI.Analysis.Calculus.Quaternion.strongDivergence e D (nullIndexEquiv d b) := by
  unfold OAI.Analysis.Calculus.Quaternion.strongDivergence
  simp only [nullMatrixReindex_apply]
  exact (nullIndexEquiv d).sum_comp (fun i =>
    ∑ α, star (e α) * D (i, α) i (nullIndexEquiv d b))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nullIndexedCurrent_strongDivergence_zero {d : ℕ} (e : Fin 3 → Quaternion ℝ)
    {A : OAI.Analysis.Calculus.Current.CurrentSpace d → OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3}
    (hA : DifferentiableAt ℝ A (nullCoordinateProjection d x))
    (hdiv : ∀ b, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p =>
      fderiv ℝ A (nullCoordinateProjection d x) (OAI.Analysis.Calculus.Current.currentDirection p)) b = 0)
    (b : Fin (d + 2)) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ (nullIndexedCurrent A) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0 := by
  have he (p : Fin (d + 2) × Fin 3) := fderiv_nullIndexedCurrent_coordinate hA p.1 p.2
  simp only [Prod.mk.eta] at he
  simp_rw [he]
  exact (strongDivergence_nullMatrixReindex d e
    (fun p => fderiv ℝ A (nullCoordinateProjection d x) (OAI.Analysis.Calculus.Current.currentDirection p)) b).trans
    (hdiv _)

end OAI.Analysis.PDE.Concentration
end
end WrapFile0384

noncomputable section WrapFile0345
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open OAI.Analysis.Calculus.Current
open scoped Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realCLM_complex_apply (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L z = z.re * L 1 + z.im * L Complex.I := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => arg 2; rw [hz]
  simp only [map_add, map_smul, smul_eq_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem imaginaryGradient_real_comp_holomorphic
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {g : ℂ → ℝ} {z : ι → ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℝ g (f z)) (a : ι) :
    imaginaryGradient (fun y => g (f y)) z a =
      OAI.Analysis.Calculus.Current.complexK (star (fderiv ℂ f z (Pi.single a 1))) *
        ((fderiv ℝ g (f z) 1) • OAI.Analysis.Calculus.Current.qi + (fderiv ℝ g (f z) Complex.I) • OAI.Analysis.Calculus.Current.qj) := by
  have hd : fderiv ℝ (fun y => g (f y)) z =
      (fderiv ℝ g (f z)).comp ((fderiv ℂ f z).restrictScalars ℝ) := by
    simpa only [Function.comp_def] using
      (hg.hasFDerivAt.comp z (hf.hasFDerivAt.restrictScalars ℝ)).fderiv
  simp only [imaginaryGradient, hd, ContinuousLinearMap.comp_apply]
  change (∑ α : Fin 3, (fderiv ℝ g (f z))
    ((fderiv ℂ f z) (imaginarySlot α • Pi.single a 1)) • threeSlots α) = _
  rw [Fin.sum_univ_three]
  change (fderiv ℝ g (f z)) ((fderiv ℂ f z) (0 • Pi.single a 1)) • (1 : Q) +
    (fderiv ℝ g (f z)) ((fderiv ℂ f z) (1 • Pi.single a 1)) • OAI.Analysis.Calculus.Current.qi +
    (fderiv ℝ g (f z)) ((fderiv ℂ f z) (Complex.I • Pi.single a 1)) • OAI.Analysis.Calculus.Current.qj = _
  simp only [zero_smul, one_smul, map_zero, map_smul, smul_eq_mul, zero_add]
  rw [realCLM_complex_apply _ (fderiv ℂ f z (Pi.single a 1)),
    realCLM_complex_apply _ (Complex.I * fderiv ℂ f z (Pi.single a 1))]
  ext <;> simp [OAI.Analysis.Calculus.Current.complexK, OAI.Analysis.Calculus.Current.qi, OAI.Analysis.Calculus.Current.qj] ; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem imaginaryGradient_real_comp_annihilates
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {g : ℂ → ℝ} {z : ι → ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℝ g (f z))
    (A : Matrix ι ι Q)
    (htan : ∀ b, ∑ a, OAI.Analysis.Calculus.Current.complexK (fderiv ℂ f z (Pi.single a 1)) * A a b = 0) :
    star (imaginaryGradient (fun y => g (f y)) z) ᵥ* A = 0 := by
  funext b
  simp only [Matrix.vecMul, dotProduct, Pi.star_apply,
    imaginaryGradient_real_comp_holomorphic hf hg, star_mul]
  have hstar (a : ι) :
      star (OAI.Analysis.Calculus.Current.complexK (star (fderiv ℂ f z (Pi.single a 1)))) =
        OAI.Analysis.Calculus.Current.complexK (fderiv ℂ f z (Pi.single a 1)) := by
    ext <;> simp [OAI.Analysis.Calculus.Current.complexK]
  simp only [hstar, mul_assoc, ← Finset.mul_sum, htan, mul_zero, Pi.zero_apply]

end OAI.Analysis.Calculus.Quaternion
end
end WrapFile0345

noncomputable section WrapFile0346
noncomputable section
namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem currentDirection_snd {d : ℕ} (p : Index d × Fin 3) :
    (currentDirection p).2 = OAI.Analysis.Calculus.Quaternion.imaginaryDirection p.1 p.2 := by
  obtain ⟨a, α⟩ := p
  fin_cases α <;> simp [currentDirection, OAI.Analysis.Calculus.Quaternion.imaginaryDirection, OAI.Analysis.Calculus.Quaternion.imaginarySlot]
  funext i
  simp [Pi.single_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem currentGradient_snd {d : ℕ} {g : (Index d → ℂ) → ℝ}
    {x : Index d → ℝ} {z : Index d → ℂ} (hg : DifferentiableAt ℝ g z) :
    OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun p => fderiv ℝ (fun q : CurrentSpace d => g q.2) (x, z) (currentDirection p)) =
      OAI.Analysis.Calculus.Quaternion.imaginaryGradient g z := by
  have hF : fderiv ℝ (fun q : CurrentSpace d => g q.2) (x, z) =
      (fderiv ℝ g z).comp (ContinuousLinearMap.snd ℝ (Index d → ℝ) (Index d → ℂ)) := by
    simpa only using! (hg.hasFDerivAt.comp (x, z)
      (ContinuousLinearMap.snd ℝ (Index d → ℝ) (Index d → ℂ)).hasFDerivAt).fderiv
  funext a
  simp only [OAI.Analysis.Calculus.Quaternion.gradientMap, OAI.Analysis.Calculus.Quaternion.imaginaryGradient, hF, ContinuousLinearMap.comp_apply]
  change (∑ α, fderiv ℝ g z ((currentDirection (a, α)).2) • OAI.Analysis.Calculus.Quaternion.threeSlots α) = _
  simp only [currentDirection_snd]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem current_smul_divergence_zero {d : ℕ}
    {g : (Index d → ℂ) → ℝ}
    {A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q}
    {x : Index d → ℝ} {z : Index d → ℂ}
    (hg : DifferentiableAt ℝ g z)
    (hA : DifferentiableAt ℝ (fun p : CurrentSpace d => A p.1 p.2) (x, z))
    (hG : star (OAI.Analysis.Calculus.Quaternion.imaginaryGradient g z) ᵥ* A x z = 0)
    (hdiv : ∀ b, OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (threeSlotMatrixDerivative A x z) b = 0)
    (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots
      (threeSlotMatrixDerivative (fun q w => g w • A q w) x z) b = 0 := by
  have hg' : DifferentiableAt ℝ (fun p : CurrentSpace d => g p.2) (x, z) :=
    hg.comp (x, z) differentiableAt_snd
  have hweighted : DifferentiableAt ℝ
      (fun p : CurrentSpace d => g p.2 • A p.1 p.2) (x, z) := hg'.smul hA
  have hG' : star (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun p => fderiv ℝ (fun q : CurrentSpace d => g q.2) (x, z) (currentDirection p)))
        ᵥ* A x z = 0 := by
    rw [currentGradient_snd hg]
    exact hG
  have h := OAI.Analysis.Calculus.Quaternion.strongDivergence_current_smul_zero OAI.Analysis.Calculus.Quaternion.threeSlots currentDirection hg' hA hG'
    (fun j => by simpa only [fderiv_currentDirection hA] using hdiv j) b
  simpa only [fderiv_currentDirection (A := fun q w => g w • A q w) hweighted] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def cutoffCurrent {d : ℕ} (g : ℂ → ℝ) (a : ℝ)
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q)
    (x : Index d → ℝ) (z : Index d → ℂ) : Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q :=
  g (phi z / (a : ℂ)) • A x z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoffCurrent_divergence_zero {d : ℕ} (g : ℂ → ℝ) (a : ℝ)
    {A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q}
    {x : Index d → ℝ} {z : Index d → ℂ} (hY : z none ≠ 0)
    (hg : DifferentiableAt ℝ g (phi z / (a : ℂ)))
    (hA : DifferentiableAt ℝ (fun p : CurrentSpace d => A p.1 p.2) (x, z))
    (htan : ∀ b, ∑ c, complexK (phaseRow (ratio z) c) * A x z c b = 0)
    (hdiv : ∀ b, OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (threeSlotMatrixDerivative A x z) b = 0)
    (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (threeSlotMatrixDerivative (cutoffCurrent g a A) x z) b = 0 := by
  have hφ : DifferentiableAt ℂ (phi : (Index d → ℂ) → ℂ) z := by
    unfold phi
    fun_prop (disch := exact mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hY)
  have hscale : DifferentiableAt ℝ (fun q : ℂ => q / (a : ℂ)) (phi z) := by fun_prop
  have hgscale : DifferentiableAt ℝ (fun q : ℂ => g (q / (a : ℂ))) (phi z) :=
    hg.comp (phi z) hscale
  apply current_smul_divergence_zero (hgscale.comp z (hφ.restrictScalars ℝ)) hA
    _ hdiv b
  apply OAI.Analysis.Calculus.Quaternion.imaginaryGradient_real_comp_annihilates hφ hgscale
  simpa only [fderiv_phi_single z hY] using htan

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoffWaveCurrent_divergence_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (g : ℂ → ℝ) (a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0)
    (hg : DifferentiableAt ℝ g (phi z / (a : ℂ))) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots
      (threeSlotMatrixDerivative (cutoffCurrent g a (waveCurrent κ cR cI v)) x z) b = 0 := by
  apply cutoffCurrent_divergence_zero g a hY hg
  · apply differentiableAt_pi.mpr
    intro i
    apply differentiableAt_pi.mpr
    intro j
    exact (contDiffAt_waveCurrent κ cR cI v x z hY i j).differentiableAt (by simp)
  · intro j
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using
      waveCurrent_image_tangent κ cR cI v x z (Pi.single j 1)
  · exact waveCurrent_strongDivergence κ cR cI v x z hY

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoffCurrent_zero_of_outside {d : ℕ} (g : ℂ → ℝ) (a R : ℝ)
    (hg : ∀ q : ℂ, R ≤ ‖q‖ → g q = 0)
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q)
    (x : Index d → ℝ) (z : Index d → ℂ) (hz : R ≤ ‖phi z / (a : ℂ)‖) :
    cutoffCurrent g a A x z = 0 := by
  simp [cutoffCurrent, hg _ hz]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoffCurrent_eq_of_inside {d : ℕ} (g : ℂ → ℝ) (a r : ℝ)
    (hg : ∀ q : ℂ, ‖q‖ ≤ r → g q = 1)
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q)
    (x : Index d → ℝ) (z : Index d → ℂ) (hz : ‖phi z / (a : ℂ)‖ ≤ r) :
    cutoffCurrent g a A x z = A x z := by
  simp [cutoffCurrent, hg _ hz]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def phaseBump : ContDiffBump (0 : ℂ) where
  rIn := 1 / 100
  rOut := 1 / 20
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def phaseCutoff : ℂ → ℝ := phaseBump

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseCutoff_contDiff : ContDiff ℝ ∞ phaseCutoff := phaseBump.contDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseCutoff_nonneg (q : ℂ) : 0 ≤ phaseCutoff q := phaseBump.nonneg

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseCutoff_le_one (q : ℂ) : phaseCutoff q ≤ 1 := phaseBump.le_one

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseCutoff_eq_one (q : ℂ) (hq : ‖q‖ ≤ 1 / 100) : phaseCutoff q = 1 := by
  apply phaseBump.one_of_mem_closedBall
  simpa [phaseBump, Metric.mem_closedBall, dist_zero_right] using hq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseCutoff_eq_zero (q : ℂ) (hq : 1 / 20 ≤ ‖q‖) : phaseCutoff q = 0 := by
  apply phaseBump.zero_of_le_dist
  simpa [phaseBump, dist_zero_right] using hq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoffCurrent_isHermitian {d : ℕ} (g : ℂ → ℝ) (a : ℝ)
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q)
    (x : Index d → ℝ) (z : Index d → ℂ) (hA : (A x z).IsHermitian) :
    (cutoffCurrent g a A x z).IsHermitian := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.conjTranspose_apply, cutoffCurrent, Matrix.smul_apply, Quaternion.star_smul]
  rw [hA.apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoffCurrent_image_tangent {d : ℕ} (g : ℂ → ℝ) (a : ℝ)
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q)
    (x : Index d → ℝ) (z : Index d → ℂ)
    (hA : ∀ v, ∑ b, complexK (phaseRow (ratio z) b) * (A x z *ᵥ v) b = 0)
    (v : Index d → OAI.Analysis.Calculus.Quaternion.Q) :
    ∑ b, complexK (phaseRow (ratio z) b) * (cutoffCurrent g a A x z *ᵥ v) b = 0 := by
  simp only [cutoffCurrent, Matrix.smul_mulVec, Pi.smul_apply, mul_smul_comm,
    ← Finset.smul_sum, hA, smul_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoffCurrent_quadratic_nonneg {d : ℕ} (g : ℂ → ℝ) (a : ℝ)
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q)
    (x : Index d → ℝ) (z : Index d → ℂ) (hg : 0 ≤ g (phi z / (a : ℂ)))
    (hA : ∀ v, 0 ≤ (∑ b, star (v b) * (A x z *ᵥ v) b).re) (v : Index d → OAI.Analysis.Calculus.Quaternion.Q) :
    0 ≤ (∑ b, star (v b) * (cutoffCurrent g a A x z *ᵥ v) b).re := by
  simp only [cutoffCurrent, Matrix.smul_mulVec, Pi.smul_apply, mul_smul_comm,
    ← Finset.smul_sum, Quaternion.re_smul, smul_eq_mul]
  exact mul_nonneg hg (hA v)

end OAI.Analysis.Calculus.Current
end
end WrapFile0346

noncomputable section WrapFile0863
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_of_locally_uniform_limit
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → Y} {v : E → Y}
    {G : E → E →L[ℝ] Y} {H : E → E →L[ℝ] E →L[ℝ] Y}
    (hu : ∀ k, ContDiff ℝ 2 (u k))
    (hv : ∀ x ∈ Ω, Tendsto (fun k ↦ u k x) atTop (𝓝 (v x)))
    (hG : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (u k)) G atTop Ω)
    (hH : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u k))) H atTop Ω) :
    ∀ x ∈ Ω, fderiv ℝ v x = G x ∧ fderiv ℝ (fderiv ℝ v) x = H x := by
  have hv' (x) (hx : x ∈ Ω) : HasFDerivAt v (G x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hG
      (fun k x _ ↦ ((hu k).differentiable (by norm_num) x).hasFDerivAt) hv hx
  have hG' (x) (hx : x ∈ Ω) : HasFDerivAt G (H x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hH
      (fun k x _ ↦ (((hu k).fderiv_right (m := 1) (by norm_num)).differentiable
        (by norm_num) x).hasFDerivAt) (fun x hx ↦ hG.tendsto_at hx) hx
  intro x hx
  refine ⟨(hv' x hx).fderiv, ?_⟩
  have he : fderiv ℝ v =ᶠ[𝓝 x] G :=
    Filter.eventually_of_mem (hΩ.mem_nhds hx) (fun y hy ↦ (hv' y hy).fderiv)
  exact he.fderiv_eq.trans (hG' x hx).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_two_of_locally_uniform_derivatives
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → Y} {v : E → Y}
    {G : E → E →L[ℝ] Y} {H : E → E →L[ℝ] E →L[ℝ] Y}
    (hu : ∀ k, ContDiff ℝ 2 (u k))
    (hv : ∀ x ∈ Ω, Tendsto (fun k ↦ u k x) atTop (𝓝 (v x)))
    (hG : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (u k)) G atTop Ω)
    (hH : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u k))) H atTop Ω) :
    ContDiffOn ℝ 2 v Ω := by
  have hv' (x) (hx : x ∈ Ω) : HasFDerivAt v (G x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hG
      (fun k x _ ↦ ((hu k).differentiable (by norm_num) x).hasFDerivAt) hv hx
  have hG' (x) (hx : x ∈ Ω) : HasFDerivAt G (H x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hH
      (fun k x _ ↦ (((hu k).fderiv_right (m := 1) (by norm_num)).differentiable
        (by norm_num) x).hasFDerivAt) (fun x hx ↦ hG.tendsto_at hx) hx
  have hHcont : ContinuousOn H Ω := hH.continuousOn (Frequently.of_forall (fun k ↦
    ((((hu k).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuous).continuousOn))
  have hGcont : ContDiffOn ℝ 1 G Ω := by
    change ContDiffOn ℝ (0 + 1) G Ω
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨fun x hx ↦ (hG' x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hHcont.congr (fun x hx ↦ (hG' x hx).fderiv)
  change ContDiffOn ℝ (1 + 1) v Ω
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  exact ⟨fun x hx ↦ (hv' x hx).differentiableAt.differentiableWithinAt, by simp,
    hGcont.congr (fun x hx ↦ (hv' x hx).fderiv)⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0863

noncomputable section WrapFile0864
open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem equicontinuous_pair {E Y Z ι : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] {f : ι → E → Y} {g : ι → E → Z}
    (hf : Equicontinuous f) (hg : Equicontinuous g) :
    Equicontinuous (fun i x ↦ (f i x, g i x)) := by
  intro x₀
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.equicontinuousAt_iff.mp (hf x₀) ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.equicontinuousAt_iff.mp (hg x₀) ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro x hx i
  exact max_lt (h₁ x (hx.trans_le (min_le_left _ _)) i)
    (h₂ x (hx.trans_le (min_le_right _ _)) i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem equicontinuous_restrict_of_fderiv_bound
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : Set E} (hconv : Convex ℝ K)
    {u : ℕ → E → Y} {M : ℝ}
    (hu : ∀ k x, x ∈ K → DifferentiableAt ℝ (u k) x)
    (hbound : ∀ k x, x ∈ K → ‖fderiv ℝ (u k) x‖ ≤ M) :
    Equicontinuous (fun k (x : K) ↦ u k x) := by
  apply equicontinuous_of_uniform_holder (α := 1) (C := M) zero_lt_one
  intro k x y
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (hu k) (hbound k) hconv y.property x.property
  simpa only [Real.rpow_one, Subtype.dist_eq, dist_eq_norm] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_three_uniform_limits
    {E Y Z W : Type*} [MetricSpace E] [CompactSpace E]
    [NormedAddCommGroup Y] [ProperSpace Y] [NormedAddCommGroup Z] [ProperSpace Z]
    [NormedAddCommGroup W] [ProperSpace W]
    (f : ℕ → E → Y) (g : ℕ → E → Z) (h : ℕ → E → W)
    (hf : ∀ k, Continuous (f k)) (hg : ∀ k, Continuous (g k)) (hh : ∀ k, Continuous (h k))
    {A B C : ℝ} (hfB : ∀ k x, ‖f k x‖ ≤ A) (hgB : ∀ k x, ‖g k x‖ ≤ B)
    (hhB : ∀ k x, ‖h k x‖ ≤ C)
    (hfe : Equicontinuous f) (hge : Equicontinuous g) (hhe : Equicontinuous h) :
    ∃ (v : E → Y) (G : E → Z) (H : E → W),
      Continuous v ∧ Continuous G ∧ Continuous H ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun k ↦ f (φ k)) v atTop ∧
      TendstoUniformly (fun k ↦ g (φ k)) G atTop ∧
      TendstoUniformly (fun k ↦ h (φ k)) H atTop := by
  let jet : ℕ → E → Y × Z × W := fun k x ↦ (f k x, g k x, h k x)
  have hc (k) : Continuous (jet k) := (hf k).prodMk ((hg k).prodMk (hh k))
  have hb (k x) : ‖jet k x‖ ≤ max A (max B C) :=
    max_le_max (hfB k x) (max_le_max (hgB k x) (hhB k x))
  have he : Equicontinuous jet := equicontinuous_pair hfe (equicontinuous_pair hge hhe)
  obtain ⟨w, hw, φ, hφ, hlim⟩ := exists_uniform_limit_of_equicontinuous jet hc hb he
  refine ⟨fun x ↦ (w x).1, fun x ↦ (w x).2.1, fun x ↦ (w x).2.2,
    hw.fst, hw.snd.fst, hw.snd.snd, φ, hφ, ?_, ?_, ?_⟩
  · exact uniformContinuous_fst.comp_tendstoUniformly hlim
  · exact (uniformContinuous_fst.comp uniformContinuous_snd).comp_tendstoUniformly hlim
  · exact (uniformContinuous_snd.comp uniformContinuous_snd).comp_tendstoUniformly hlim

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_jet_uniform_limit_on_compact_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 2 (u k))
    {α C M₀ M₁ M₂ : ℝ} (hα : 0 < α)
    (h₀ : ∀ k x, x ∈ K → ‖u k x‖ ≤ M₀)
    (h₁ : ∀ k x, x ∈ K → ‖fderiv ℝ (u k) x‖ ≤ M₁)
    (h₂ : ∀ k x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M₂)
    (hholder : ∀ k x, x ∈ K → ∀ y, y ∈ K →
      ‖fderiv ℝ (fderiv ℝ (u k)) x - fderiv ℝ (fderiv ℝ (u k)) y‖ ≤ C * (dist x y) ^ α) :
    ∃ (v : K → ℝ) (G : K → E →L[ℝ] ℝ) (H : K → E →L[ℝ] E →L[ℝ] ℝ),
      Continuous v ∧ Continuous G ∧ Continuous H ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun k (x : K) ↦ u (φ k) x) v atTop ∧
      TendstoUniformly (fun k (x : K) ↦ fderiv ℝ (u (φ k)) x) G atTop ∧
      TendstoUniformly (fun k (x : K) ↦ fderiv ℝ (fderiv ℝ (u (φ k))) x) H atTop := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hd₁ (k) : ContDiff ℝ 1 (fderiv ℝ (u k)) := (hu k).fderiv_right (by norm_num)
  have hd₂ (k) : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ (u k))) :=
    (hd₁ k).fderiv_right (by norm_num)
  have he₀ : Equicontinuous (fun k (x : K) ↦ u k x) :=
    equicontinuous_restrict_of_fderiv_bound hconv
      (fun k x _ ↦ (hu k).differentiable (by norm_num) x) h₁
  have he₁ : Equicontinuous (fun k (x : K) ↦ fderiv ℝ (u k) x) :=
    equicontinuous_restrict_of_fderiv_bound hconv
      (fun k x _ ↦ (hd₁ k).differentiable (by norm_num) x) h₂
  have he₂ : Equicontinuous (fun k (x : K) ↦ fderiv ℝ (fderiv ℝ (u k)) x) :=
    equicontinuous_of_uniform_holder (u := fun k (x : K) ↦ fderiv ℝ (fderiv ℝ (u k)) x) hα
      (fun k (x : K) (y : K) ↦ hholder k x x.property y y.property)
  exact exists_three_uniform_limits
    (fun k (x : K) ↦ u k x) (fun k (x : K) ↦ fderiv ℝ (u k) x)
    (fun k (x : K) ↦ fderiv ℝ (fderiv ℝ (u k)) x)
    (fun k ↦ (hu k).continuous.comp continuous_subtype_val)
    (fun k ↦ (hd₁ k).continuous.comp continuous_subtype_val)
    (fun k ↦ (hd₂ k).continuous.comp continuous_subtype_val)
    (fun k x ↦ h₀ k x x.property) (fun k x ↦ h₁ k x x.property)
    (fun k x ↦ h₂ k x x.property) he₀ he₁ he₂

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0864

noncomputable section WrapFile1617
open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem equicontinuous_of_local_holder {E Y ι : Type*}
    [PseudoMetricSpace E] [NormedAddCommGroup Y] {u : ι → E → Y}
    (hlocal : ∀ x₀, ∃ r α C : ℝ, 0 < r ∧ 0 < α ∧
      ∀ i x, dist x x₀ < r → ‖u i x₀ - u i x‖ ≤ C * dist x₀ x ^ α) :
    Equicontinuous u := by
  intro x₀
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨r, α, C, hr, hα, hbound⟩ := hlocal x₀
  have ht : Tendsto (fun d : ℝ ↦ C * d ^ α) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using
      (show Continuous (fun d : ℝ ↦ C * d ^ α) from
        continuous_const.mul (Real.continuous_rpow_const hα.le)).tendsto 0
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp (ht (Iio_mem_nhds hε))
  refine ⟨min r δ, lt_min hr hδ, ?_⟩
  intro x hx i
  have hd : dist x₀ x ∈ ball (0 : ℝ) δ := by
    simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg,
      dist_comm x₀ x] using hx.trans_le (min_le_right r δ)
  have hb : dist (u i x₀) (u i x) ≤ C * dist x₀ x ^ α := by
    simpa only [dist_eq_norm] using hbound i x (hx.trans_le (min_le_left r δ))
  exact hb.trans_lt (hsmall hd)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem equicontinuous_restrict_of_open_fderiv_bound
    {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : ι → E → Y} {M : ℝ}
    (hu : ∀ i x, x ∈ Ω → DifferentiableAt ℝ (u i) x)
    (hbound : ∀ i x, x ∈ Ω → ‖fderiv ℝ (u i) x‖ ≤ M) :
    Equicontinuous (fun i (x : Ω) ↦ u i x) := by
  apply equicontinuous_of_local_holder
  intro x₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x₀ x₀.property
  refine ⟨r, 1, M, hr, zero_lt_one, ?_⟩
  intro i x hx
  have hx' : (x : E) ∈ ball (x₀ : E) r := hx
  have hx₀ : (x₀ : E) ∈ ball (x₀ : E) r := mem_ball_self hr
  have hb := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ hu i z (hball hz)) (fun z hz ↦ hbound i z (hball hz))
    (convex_ball (x₀ : E) r) hx' hx₀
  simpa only [Real.rpow_one, Subtype.dist_eq, dist_eq_norm] using hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem equicontinuous_restrict_of_compact_holder
    {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup Y] {Ω : Set E} (hΩ : IsOpen Ω) {u : ι → E → Y}
    (hholder : ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ α C : ℝ, 0 < α ∧
      ∀ i x, x ∈ K → ∀ y, y ∈ K → ‖u i x - u i y‖ ≤ C * dist x y ^ α) :
    Equicontinuous (fun i (x : Ω) ↦ u i x) := by
  apply equicontinuous_of_local_holder
  intro x₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x₀ x₀.property
  have hh : 0 < r / 2 := by positivity
  have hKΩ : closedBall (x₀ : E) (r / 2) ⊆ Ω :=
    (closedBall_subset_ball (by linarith : r / 2 < r)).trans hball
  obtain ⟨α, C, hα, hC⟩ := hholder _ (isCompact_closedBall _ _) hKΩ
  refine ⟨r / 2, α, C, hh, hα, ?_⟩
  intro i x hx
  exact hC i x₀ (mem_closedBall_self hh.le) x (mem_closedBall.mpr hx.le)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1617
