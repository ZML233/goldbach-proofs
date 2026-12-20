import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part002
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part003
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part006

noncomputable section WrapFile0315
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev CoordinateSpace (m s : ℕ) := EuclideanSpace ℝ (Fin m × Fin s)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def coordinateVector {m s : ℕ} (i : Fin m × Fin s) : CoordinateSpace m s :=
  EuclideanSpace.single i 1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def realGradient {m s : ℕ} (f : CoordinateSpace m s → ℝ) (x : CoordinateSpace m s) :
    Fin m × Fin s → ℝ :=
  fun i ↦ fderiv ℝ f x (coordinateVector i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def realHessian {m s : ℕ} (f : CoordinateSpace m s → ℝ) (x : CoordinateSpace m s) :
    Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ :=
  fun i j ↦ (fderiv ℝ (fderiv ℝ f) x (coordinateVector i)) (coordinateVector j)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionHessian {m s : ℕ} (e : Fin s → Quaternion ℝ)
    (f : CoordinateSpace m s → ℝ) (x : CoordinateSpace m s) :
    Matrix (Fin m) (Fin m) (Quaternion ℝ) :=
  OAI.Analysis.Calculus.Quaternion.hessianMap e (realHessian f x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionGradient {m s : ℕ} (e : Fin s → Quaternion ℝ)
    (f : CoordinateSpace m s → ℝ) (x : CoordinateSpace m s) : Fin m → Quaternion ℝ :=
  OAI.Analysis.Calculus.Quaternion.gradientMap e (realGradient f x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realHessian_add_smul {m s : ℕ} {f g : CoordinateSpace m s → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (c : ℝ) (x : CoordinateSpace m s) :
    realHessian (fun y ↦ f y + c • g y) x = realHessian f x + c • realHessian g x := by
  have hf₁ := hf.differentiable (by norm_num)
  have hg₁ := hg.differentiable (by norm_num)
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg₂ := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD : fderiv ℝ (fun y ↦ f y + c • g y) =
      fun y ↦ fderiv ℝ f y + c • fderiv ℝ g y := by
    funext y
    exact ((hf₁ y).hasFDerivAt.add ((hg₁ y).hasFDerivAt.const_smul c)).fderiv
  have hD₂ : fderiv ℝ (fun y ↦ fderiv ℝ f y + c • fderiv ℝ g y) x =
      fderiv ℝ (fderiv ℝ f) x + c • fderiv ℝ (fderiv ℝ g) x :=
    ((hf₂ x).hasFDerivAt.add ((hg₂ x).hasFDerivAt.const_smul c)).fderiv
  apply Matrix.ext
  intro i j
  simp only [realHessian]
  rw [hD, hD₂]
  simp only [realHessian, add_apply, smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_add_smul {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f g : CoordinateSpace m s → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (c : ℝ) (x : CoordinateSpace m s) :
    quaternionHessian e (fun y ↦ f y + c • g y) x =
      quaternionHessian e f x + c • quaternionHessian e g x := by
  simp only [quaternionHessian, realHessian_add_smul hf hg, OAI.Analysis.Calculus.Quaternion.hessianMap_add, OAI.Analysis.Calculus.Quaternion.hessianMap_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realHessian_isSymm {m s : ℕ} {f : CoordinateSpace m s → ℝ}
    {x : CoordinateSpace m s} (hf : ContDiffAt ℝ 2 f x) :
    (realHessian f x).IsSymm := by
  apply Matrix.ext
  intro i j
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq (coordinateVector j) (coordinateVector i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_isHermitian {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace m s → ℝ} {x : CoordinateSpace m s}
    (hf : ContDiffAt ℝ 2 f x) :
    (quaternionHessian e f x).IsHermitian :=
  OAI.Analysis.Calculus.Quaternion.hessianMap_isHermitian e _ (realHessian_isSymm hf)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realHessian_trace {m s : ℕ} (f : CoordinateSpace m s → ℝ)
    (x : CoordinateSpace m s) :
    Matrix.trace (realHessian f x) = Laplacian.laplacian f x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin m × Fin s) ℝ)]
  simp [Matrix.trace, Matrix.diag, realHessian, coordinateVector, iteratedFDeriv_two_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_trace {m s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    {f : CoordinateSpace m s → ℝ} {x : CoordinateSpace m s}
    (hf : ContDiffAt ℝ 2 f x) :
    Matrix.trace (quaternionHessian e f x) =
      ((Laplacian.laplacian f x : ℝ) : Quaternion ℝ) := by
  rw [quaternionHessian, OAI.Analysis.Calculus.Quaternion.hessianMap_trace e he _ (realHessian_isSymm hf), realHessian_trace]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_norm_sq_bilinear {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v w : E) : (fderiv ℝ (fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2)) x v) w =
      2 * inner ℝ v w := by
  rw [fderiv_norm_sq, fderiv_const_smul (innerSL ℝ).differentiableAt]
  simp only [ContinuousLinearMap.fderiv, smul_apply]
  change (2 : ℕ) • (inner ℝ v w) = 2 * inner ℝ v w
  simp [two_smul, two_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realHessian_norm_sq {m s : ℕ} (x : CoordinateSpace m s) :
    realHessian (fun y : CoordinateSpace m s ↦ ‖y‖ ^ 2) x =
      (2 : ℝ) • (1 : Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ) := by
  ext i j
  simp [realHessian, hessian_norm_sq_bilinear, coordinateVector,
    EuclideanSpace.inner_single_left, PiLp.single_apply, Matrix.one_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x v w : E) :
    (fderiv ℝ (fderiv ℝ (fun y ↦ f y * g y)) x v) w =
      f x * (fderiv ℝ (fderiv ℝ g) x v) w +
      g x * (fderiv ℝ (fderiv ℝ f) x v) w +
      fderiv ℝ f x v * fderiv ℝ g x w + fderiv ℝ g x v * fderiv ℝ f x w := by
  have hf₁ := hf.differentiable (by norm_num)
  have hg₁ := hg.differentiable (by norm_num)
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg₂ := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD : fderiv ℝ (fun y ↦ f y * g y) =
      fun y ↦ f y • fderiv ℝ g y + g y • fderiv ℝ f y := by
    funext y
    exact fderiv_fun_mul (hf₁ y) (hg₁ y)
  have hD₂ := ((hf₁ x).hasFDerivAt.smul (hg₂ x).hasFDerivAt).add
    ((hg₁ x).hasFDerivAt.smul (hf₂ x).hasFDerivAt)
  have hD₂' := hD₂.fderiv
  simp only [Pi.add_def, Pi.smul_apply'] at hD₂'
  rw [hD, hD₂']
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realHessian_mul {m s : ℕ} {f g : CoordinateSpace m s → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : CoordinateSpace m s) :
    realHessian (fun y ↦ f y * g y) x =
      f x • realHessian g x + g x • realHessian f x +
      Matrix.of (fun i j ↦ realGradient f x i * realGradient g x j) +
      Matrix.of (fun i j ↦ realGradient g x i * realGradient f x j) := by
  ext i j
  exact hessian_mul hf hg x (coordinateVector i) (coordinateVector j)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_mul {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f g : CoordinateSpace m s → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : CoordinateSpace m s) :
    quaternionHessian e (fun y ↦ f y * g y) x =
      f x • quaternionHessian e g x + g x • quaternionHessian e f x +
      Matrix.of (fun i j ↦ quaternionGradient e f x i * star (quaternionGradient e g x j)) +
      Matrix.of (fun i j ↦ quaternionGradient e g x i * star (quaternionGradient e f x j)) := by
  unfold quaternionHessian quaternionGradient
  rw [realHessian_mul hf hg]
  exact OAI.Analysis.Calculus.Quaternion.hessian_product_algebra e _ _ _ _ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realHessian_bilinear {m s : ℕ} (f : CoordinateSpace m s → ℝ)
    (x v w : CoordinateSpace m s) :
    (∑ i, ∑ j, v i * realHessian f x i j * w j) =
      (fderiv ℝ (fderiv ℝ f) x v) w := by
  have hv : (∑ i, v i • coordinateVector i) = v := by
    simpa [coordinateVector] using (EuclideanSpace.basisFun (Fin m × Fin s) ℝ).sum_repr v
  have hw : (∑ i, w i • coordinateVector i) = w := by
    simpa [coordinateVector] using (EuclideanSpace.basisFun (Fin m × Fin s) ℝ).sum_repr w
  symm
  calc
    (fderiv ℝ (fderiv ℝ f) x v) w =
        (fderiv ℝ (fderiv ℝ f) x (∑ i, v i • coordinateVector i))
          (∑ j, w j • coordinateVector j) := by rw [hv, hw]
    _ = _ := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold realHessian
      ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realHessian_neg_posSemidef_of_localMax {m s : ℕ}
    {f : CoordinateSpace m s → ℝ} {x : CoordinateSpace m s}
    (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) :
    (-realHessian f x).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, ?_⟩
  · exact (Matrix.isHermitian_iff_isSymm.mpr (realHessian_isSymm hf.contDiffAt)).neg
  · intro z
    let v : CoordinateSpace m s := WithLp.toLp 2 z
    have h := hessian_nonpos_of_localMax hf hmax v
    rw [← realHessian_bilinear f x v v] at h
    have heq : star z ⬝ᵥ (-realHessian f x *ᵥ z) =
        -(∑ i, ∑ j, v i * realHessian f x i j * v j) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum, neg_mul, mul_neg, Finset.sum_neg_distrib]
      simp only [v, mul_assoc]
    rw [heq]
    exact neg_nonneg.mpr h

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0315

noncomputable section WrapFile0325
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix MatrixOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionForm {m : ℕ} (A : Matrix (Fin m) (Fin m) (Quaternion ℝ))
    (z : Fin m → Quaternion ℝ) : Quaternion ℝ :=
  ∑ i, ∑ j, star (z i) * A i j * z j

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionForm_add {m : ℕ} (A B : Matrix (Fin m) (Fin m) (Quaternion ℝ))
    (z : Fin m → Quaternion ℝ) : quaternionForm (A + B) z =
      quaternionForm A z + quaternionForm B z := by
  simp [quaternionForm, mul_add, add_mul, Finset.sum_add_distrib]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionForm_sum {m : ℕ} {ι : Type*} (t : Finset ι)
    (A : ι → Matrix (Fin m) (Fin m) (Quaternion ℝ)) (z : Fin m → Quaternion ℝ) :
    quaternionForm (∑ k ∈ t, A k) z = ∑ k ∈ t, quaternionForm (A k) z := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [quaternionForm]
  | @insert k t hk ih => simp [hk, quaternionForm_add, ih]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianMap_sum {m s : ℕ} {ι : Type*} (t : Finset ι)
    (e : Fin s → Quaternion ℝ) (A : ι → Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ) :
    OAI.Analysis.Calculus.Quaternion.hessianMap e (∑ k ∈ t, A k) = ∑ k ∈ t, OAI.Analysis.Calculus.Quaternion.hessianMap e (A k) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Matrix.ext
    intro i j
    simp [OAI.Analysis.Calculus.Quaternion.hessianMap]
  | @insert k t hk ih => simp [hk, OAI.Analysis.Calculus.Quaternion.hessianMap_add, ih]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionForm_outer_nonneg {m : ℕ} (g z : Fin m → Quaternion ℝ) :
    0 ≤ (quaternionForm (OAI.Analysis.Calculus.Quaternion.outer g) z).re := by
  simpa only [quaternionForm, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    using OAI.Analysis.Calculus.Quaternion.outer_quadratic_nonneg g z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianMap_nonneg {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {H : Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ} (hH : H.PosSemidef)
    (z : Fin m → Quaternion ℝ) : 0 ≤ (quaternionForm (OAI.Analysis.Calculus.Quaternion.hessianMap e H) z).re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.nonneg
  rw [Matrix.star_eq_conjTranspose]
  have hC : Cᴴ * C = ∑ k, Matrix.of (fun i j ↦ C k i * C k j) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.sum_apply]
  rw [hC, hessianMap_sum]
  have hrow (k : Fin m × Fin s) :
      OAI.Analysis.Calculus.Quaternion.hessianMap e (Matrix.of (fun i j ↦ C k i * C k j)) =
        OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap e (fun i ↦ C k i)) := OAI.Analysis.Calculus.Quaternion.hessianMap_rankOne e (fun i ↦ C k i)
  simp_rw [hrow]
  rw [quaternionForm_sum]
  have hre : (∑ k, quaternionForm (OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap e (fun i ↦ C k i))) z).re =
      ∑ k, (quaternionForm (OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap e (fun i ↦ C k i))) z).re := by
    let F : Fin m × Fin s → Quaternion ℝ := fun k ↦
      quaternionForm (OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap e (fun i ↦ C k i))) z
    change (∑ k, F k).re = ∑ k, (F k).re
    generalize (Finset.univ : Finset (Fin m × Fin s)) = t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert k t hk ih => simp [hk, ih]
  rw [hre]
  exact Finset.sum_nonneg fun k _ ↦ quaternionForm_outer_nonneg _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_nonpos_of_localMax {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace m s → ℝ} {x : CoordinateSpace m s}
    (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) (z : Fin m → Quaternion ℝ) :
    (quaternionForm (quaternionHessian e f x) z).re ≤ 0 := by
  have h := hessianMap_nonneg e (realHessian_neg_posSemidef_of_localMax hf hmax) z
  have hn : OAI.Analysis.Calculus.Quaternion.hessianMap e (-realHessian f x) = -quaternionHessian e f x := by
    apply Matrix.ext
    intro i j
    simp [OAI.Analysis.Calculus.Quaternion.hessianMap, quaternionHessian, Finset.sum_neg_distrib]
  rw [hn] at h
  simpa [quaternionForm, mul_neg, neg_mul, Finset.sum_neg_distrib] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianMap_one {m s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α, e α * star (e α) = 1) :
    OAI.Analysis.Calculus.Quaternion.hessianMap (m := Fin m) e (1 : Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ) =
      s • (1 : Matrix (Fin m) (Fin m) (Quaternion ℝ)) := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j
    simp [OAI.Analysis.Calculus.Quaternion.hessianMap, Matrix.one_apply, he]
  · simp [OAI.Analysis.Calculus.Quaternion.hessianMap, hij]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_four_norm_sq {m : ℕ} (x : CoordinateSpace m 4) :
    quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y : CoordinateSpace m 4 ↦ ‖y‖ ^ 2) x =
      (8 : ℝ) • (1 : Matrix (Fin m) (Fin m) (Quaternion ℝ)) := by
  have he (α : Fin 4) : OAI.Analysis.Calculus.Quaternion.fourSlots α * star (OAI.Analysis.Calculus.Quaternion.fourSlots α) = 1 := by
    fin_cases α <;> ext <;> norm_num [OAI.Analysis.Calculus.Quaternion.fourSlots, Quaternion.re_mul]
  unfold quaternionHessian
  rw [realHessian_norm_sq, OAI.Analysis.Calculus.Quaternion.hessianMap_smul, hessianMap_one OAI.Analysis.Calculus.Quaternion.fourSlots he]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0325

noncomputable section WrapFile0326
noncomputable section

namespace OAI.OLinearAlgebra.Moore

open scoped MatrixOrder ComplexOrder
open Matrix OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def complexVector {n : ℕ} (z : Fin n → Quaternion ℝ) : Fin n × Fin 2 → ℂ :=
  fun i ↦ quaternionMatrix (z i.1) i.2 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionVector {n : ℕ} (v : Fin n × Fin 2 → ℂ) : Fin n → Quaternion ℝ :=
  fun i ↦ ⟨(v (i, 0)).re, (v (i, 0)).im, -(v (i, 1)).re, (v (i, 1)).im⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem complexVector_quaternionVector {n : ℕ} (v : Fin n × Fin 2 → ℂ) :
    complexVector (quaternionVector v) = v := by
  funext ⟨i, a⟩
  fin_cases a <;> apply Complex.ext <;> simp [complexVector, quaternionVector, quaternionMatrix]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem quaternionVector_complexVector {n : ℕ} (z : Fin n → Quaternion ℝ) :
    quaternionVector (complexVector z) = z := by
  funext i
  ext <;> simp [complexVector, quaternionVector, quaternionMatrix]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem complexVector_zero (n : ℕ) : complexVector (0 : Fin n → Quaternion ℝ) = 0 := by
  funext ⟨i, a⟩
  fin_cases a <;> apply Complex.ext <;> simp [complexVector, quaternionMatrix]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem quaternionVector_zero (n : ℕ) :
    quaternionVector (0 : Fin n × Fin 2 → ℂ) = 0 := by
  funext i
  ext <;> simp [quaternionVector]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexVector_injective (n : ℕ) :
    Function.Injective (complexVector (n := n)) :=
  Function.LeftInverse.injective quaternionVector_complexVector

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionVector_injective (n : ℕ) :
    Function.Injective (quaternionVector (n := n)) :=
  Function.LeftInverse.injective complexVector_quaternionVector

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionMatrix_triple_entry (p q r : Quaternion ℝ) :
    quaternionMatrix (star p * q * r) 0 0 =
      ∑ a : Fin 2, ∑ b : Fin 2,
        star (quaternionMatrix p a 0) * quaternionMatrix q a b * quaternionMatrix r b 0 := by
  rw [quaternionMatrix_mul, quaternionMatrix_mul, quaternionMatrix_star]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexVector_quadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (z : Fin n → Quaternion ℝ) :
    star (complexVector z) ⬝ᵥ complexify A *ᵥ complexVector z =
      quaternionMatrix (OAI.Analysis.PDE.Dirichlet.quaternionForm A z) 0 0 := by
  change _ = quaternionMatrixHom (∑ i, ∑ j, star (z i) * A i j * z j) 0 0
  simp only [map_sum, Matrix.sum_apply]
  change _ = ∑ i, ∑ j, quaternionMatrix (star (z i) * A i j * z j) 0 0
  simp only [quaternionMatrix_triple_entry]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.mul_sum,
    complexVector, complexify, Pi.star_apply, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexVector_quadratic_re {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (z : Fin n → Quaternion ℝ) :
    (star (complexVector z) ⬝ᵥ complexify A *ᵥ complexVector z).re =
      (OAI.Analysis.PDE.Dirichlet.quaternionForm A z).re := by
  rw [complexVector_quadratic]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hermitian_quadratic_im {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ A *ᵥ v).im = 0 := by
  have h := congrArg Complex.im (hA.star_dotProduct_mulVec_comm v v)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_posSemidef_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian) :
    (complexify A).PosSemidef ↔ ∀ z, 0 ≤ (OAI.Analysis.PDE.Dirichlet.quaternionForm A z).re := by
  constructor
  · intro h z
    have hz := h.dotProduct_mulVec_nonneg (complexVector z)
    have hre := (Complex.nonneg_iff.mp hz).1
    simpa only [complexVector_quadratic_re] using hre
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (complexify_isHermitian hA) ?_
    intro v
    apply Complex.nonneg_iff.mpr
    constructor
    · have hz := h (quaternionVector v)
      rwa [← complexVector_quadratic_re, complexVector_quaternionVector] at hz
    · exact (hermitian_quadratic_im (complexify_isHermitian hA) v).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_posDef_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian) :
    (complexify A).PosDef ↔ ∀ z ≠ 0, 0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm A z).re := by
  constructor
  · intro h z hz
    have hcz : complexVector z ≠ 0 := by
      intro heq
      exact hz ((complexVector_injective n) (heq.trans (complexVector_zero n).symm))
    have hq := h.dotProduct_mulVec_pos hcz
    have hre := (Complex.pos_iff.mp hq).1
    simpa only [complexVector_quadratic_re] using hre
  · intro h
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (complexify_isHermitian hA) ?_
    intro v hv
    have hqv : quaternionVector v ≠ 0 := by
      intro heq
      exact hv ((quaternionVector_injective n) (heq.trans (quaternionVector_zero n).symm))
    apply Complex.pos_iff.mpr
    constructor
    · have hz := h (quaternionVector v) hqv
      rwa [← complexVector_quadratic_re, complexVector_quaternionVector] at hz
    · exact (hermitian_quadratic_im (complexify_isHermitian hA) v).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_hessianMap_posSemidef {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ} (hH : H.PosSemidef) :
    (complexify (OAI.Analysis.Calculus.Quaternion.hessianMap e H)).PosSemidef := by
  apply (complexify_posSemidef_iff (OAI.Analysis.Calculus.Quaternion.hessianMap_isHermitian e H hH.isHermitian.isSymm)).mpr
  exact OAI.Analysis.PDE.Dirichlet.hessianMap_nonneg e hH

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_hessianMap_nonneg {n s : ℕ}
    (e : Fin s → Quaternion ℝ) (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : A.IsHermitian) (hpos : ∀ z ≠ 0, 0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm A z).re)
    (hAC : A * C = 1) (hCA : C * A = 1) (hdet : 0 ≤ mooreDet n A)
    {H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ} (hH : H.PosSemidef) :
    0 ≤ mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.hessianMap e H) := by
  exact mooreDifferential_nonneg n A (OAI.Analysis.Calculus.Quaternion.hessianMap e H) C
    ((complexify_posDef_iff hA).mpr hpos) (complexify_hessianMap_posSemidef e hH)
    hAC hCA hdet

end OAI.OLinearAlgebra.Moore
end
end WrapFile0326

noncomputable section WrapFile0327
noncomputable section

namespace OAI.OLinearAlgebra.Moore

open Matrix OAI.Analysis.PDE.Dirichlet
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionMulVecLinear {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (Fin n → Quaternion ℝ) →ₗ[ℝ] (Fin n → Quaternion ℝ) where
  toFun := A.mulVec
  map_add' := A.mulVec_add
  map_smul' := by
    intro c z
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.smul_sum]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionForm_eq_dotProduct {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (z : Fin n → Quaternion ℝ) :
    OAI.Analysis.PDE.Dirichlet.quaternionForm A z = star z ⬝ᵥ A *ᵥ z := by
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionForm, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply,
    mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionMulVec_injective_of_pos {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hpos : ∀ z ≠ 0, 0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm A z).re) : Function.Injective A.mulVec := by
  change Function.Injective (quaternionMulVecLinear A)
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro z hz
  by_contra hne
  have hp := hpos z hne
  have hz' : A *ᵥ z = 0 := hz
  rw [quaternionForm_eq_dotProduct, hz'] at hp
  simp at hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_quaternion_inverse_of_pos {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hpos : ∀ z ≠ 0, 0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm A z).re) :
    ∃ C : Matrix (Fin n) (Fin n) (Quaternion ℝ), A * C = 1 ∧ C * A = 1 := by
  have hi := quaternionMulVec_injective_of_pos A hpos
  have hs : Function.Surjective (quaternionMulVecLinear A) :=
    LinearMap.surjective_of_injective hi
  choose v hv using hs
  let C : Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun i j ↦ v (Pi.single j 1) i
  have hAC : A * C = 1 := by
    apply Matrix.ext
    intro i j
    have h := congrFun (hv (Pi.single j 1)) i
    change (A *ᵥ v (Pi.single j 1)) i = (Pi.single j (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i at h
    change (A *ᵥ v (Pi.single j 1)) i = (1 : Matrix _ _ _) i j
    simpa only [Matrix.one_apply, Pi.single_apply, eq_comm] using h
  refine ⟨C, hAC, ?_⟩
  have he : A * (C * A) = A * 1 := by rw [← Matrix.mul_assoc, hAC, one_mul, mul_one]
  apply Matrix.ext
  intro i j
  apply congrFun (hi (a₁ := fun k ↦ (C * A) k j) (a₂ := fun k ↦ (1 : Matrix _ _ _) k j) ?_) i
  funext k
  exact congrFun (congrFun he k) j

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_quaternion_inverse_of_complexify_posDef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (complexify A).PosDef) :
    ∃ C : Matrix (Fin n) (Fin n) (Quaternion ℝ), A * C = 1 ∧ C * A = 1 :=
  exists_quaternion_inverse_of_pos A
    ((complexify_posDef_iff (isHermitian_of_complexify hA.isHermitian)).mp hA)

end OAI.OLinearAlgebra.Moore
end
end WrapFile0327

noncomputable section WrapFile0329
noncomputable section

namespace OAI.OLinearAlgebra.Moore

open Matrix Set
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_sub {m n : Type*} (A B : Matrix m n (Quaternion ℝ)) :
    complexify (A - B) = complexify A - complexify B := by
  apply Matrix.ext
  intro ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M a b)
    (quaternionMatrixHom.map_sub (A i j) (B i j))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_eq_complex_inverse {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : D.IsHermitian) :
    mooreDifferential n A D = mooreDet n A *
      (((complexify A)⁻¹ * complexify D).trace.re / 2) := by
  obtain ⟨C, hAC, hCA⟩ := exists_quaternion_inverse_of_complexify_posDef A hA
  have hi : (complexify A)⁻¹ = complexify C := by
    apply Matrix.inv_eq_right_inv
    rw [← complexify_mul, hAC, complexify_one]
  rw [mooreDifferential_inverse n A D C (isHermitian_of_complexify hA.isHermitian)
    hD hAC hCA, hi, ← complexify_mul, complexify_trace_real]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complex_posDef_segment_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) • (1 : Matrix ι ι ℂ) + t • A).PosDef := by
  by_cases he : t = 1
  · simpa [he] using hA
  · exact (Matrix.PosDef.one.smul (sub_pos.mpr (lt_of_le_of_ne ht.2 he))).add_posSemidef
      (hA.posSemidef.smul ht.1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuousAt_complex_matrix_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) : ContinuousAt Inv.inv A := by
  apply continuousAt_matrix_inv
  have hd : A.det ≠ 0 := hA.det_pos.ne'
  simpa only [Ring.inverse_eq_inv'] using!
    (continuousAt_id.inv₀ hd : ContinuousAt (fun z : ℂ ↦ z⁻¹) A.det)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_pos_of_complexify_posDef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (complexify A).PosDef) :
    0 < mooreDet n A := by
  let D := A - 1
  let B : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun t ↦ 1 + t • D
  have hD : D.IsHermitian := (isHermitian_of_complexify hA.isHermitian).sub isHermitian_one
  have hBform (t : ℝ) : complexify (B t) =
      (1 - t) • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) + t • complexify A := by
    simp only [B, D, complexify_add, complexify_real_smul, complexify_sub, complexify_one,
      smul_sub, sub_smul, one_smul]
    abel
  have hBpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (complexify (B t)).PosDef := by
    rw [hBform]
    exact complex_posDef_segment_identity hA ht
  have hBcont : Continuous (fun t ↦ complexify (B t)) := by
    simp_rw [hBform]
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let c : ℝ → ℝ := fun t ↦ (((complexify (B t))⁻¹ * complexify D).trace.re / 2)
  have hc : ContinuousOn c (Icc (0 : ℝ) 1) := by
    intro t ht
    have hi : ContinuousAt (fun s : ℝ ↦ (complexify (B s))⁻¹) t :=
      (continuousAt_complex_matrix_inverse (hBpos t ht)).comp
        (f := fun s : ℝ ↦ complexify (B s)) hBcont.continuousAt
    have htrace : ContinuousAt (fun s : ℝ ↦
        ((complexify (B s))⁻¹ * complexify D).trace) t := by
      exact continuous_id.matrix_trace.continuousAt.comp
        (f := fun s : ℝ ↦ (complexify (B s))⁻¹ * complexify D) (hi.mul continuousAt_const)
    have hr : ContinuousAt (fun s : ℝ ↦
        ((complexify (B s))⁻¹ * complexify D).trace.re) t :=
      Complex.continuous_re.continuousAt.comp
        (f := fun s : ℝ ↦ ((complexify (B s))⁻¹ * complexify D).trace) htrace
    exact (hr.div_const 2).continuousWithinAt
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s ↦ mooreDet n (B s)) (c t * mooreDet n (B t)) t := by
    have hentry (i j : Fin n) : HasDerivAt (fun s ↦ B s i j) (D i j) t := by
      convert! (hasDerivAt_const t ((1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j)).add
        ((hasDerivAt_id t).smul_const (D i j)) using 1
      simp
    convert! hasDerivAt_mooreDet_path n B D t hentry using 1
    rw [mooreDifferential_eq_complex_inverse (B t) D (hBpos t ht) hD]
    exact mul_comm _ _
  have hp := positive_of_scalar_linear_ode hc hder
    (show 0 < mooreDet n (B 0) by simp [B, mooreDet_identity])
  simpa [B, D] using hp

end OAI.OLinearAlgebra.Moore
end
end WrapFile0329

noncomputable section WrapFile0330
noncomputable section

namespace OAI.OLinearAlgebra.Moore

open Matrix Set
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_zero {m n : Type*} :
    complexify (0 : Matrix m n (Quaternion ℝ)) = 0 := by
  apply Matrix.ext
  intro ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M a b) quaternionMatrix_zero

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complex_congruence_diag {ι : Type*} [Fintype ι]
    (A C : Matrix ι ι ℂ) (i : ι) :
    (C * A * Cᴴ) i i =
      star (fun j ↦ star (C i j)) ⬝ᵥ A *ᵥ (fun j ↦ star (C i j)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
    Pi.star_apply, star_star, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complex_trace_mul_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosSemidef) (hB0 : B ≠ 0) :
    0 < (A * B).trace.re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [star_eq_conjTranspose] at hB0 ⊢
  have hC0 : C ≠ 0 := by
    intro h
    apply hB0
    simp [h]
  obtain ⟨i, j, hij⟩ : ∃ i j, C i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hC0 (Matrix.ext h)
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hP := hA.posSemidef.mul_mul_conjTranspose_same C
  have heq : (C * A * Cᴴ).trace.re = ∑ k, ((C * A * Cᴴ) k k).re := by
    simp [Matrix.trace]
  rw [heq]
  apply Finset.sum_pos'
  · intro k _
    exact (Complex.nonneg_iff.mp (hP.diag_nonneg (i := k))).1
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [complex_congruence_diag]
    apply (Complex.pos_iff.mp (hA.dotProduct_mulVec_pos ?_)).1
    intro h
    have he := congrFun h j
    simp only [Pi.zero_apply, star_eq_zero] at he
    exact hij he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_nonneg_of_posDef {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : (complexify D).PosSemidef) :
    0 ≤ mooreDifferential n A D := by
  obtain ⟨C, hAC, hCA⟩ := exists_quaternion_inverse_of_complexify_posDef A hA
  exact mooreDifferential_nonneg n A D C hA hD hAC hCA
    (mooreDet_pos_of_complexify_posDef A hA).le

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_pos_of_posDef {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : (complexify D).PosSemidef) (hD0 : D ≠ 0) :
    0 < mooreDifferential n A D := by
  rw [mooreDifferential_eq_complex_inverse A D hA (isHermitian_of_complexify hD.isHermitian)]
  apply mul_pos (mooreDet_pos_of_complexify_posDef A hA)
  apply div_pos _ (by norm_num)
  apply complex_trace_mul_pos hA.inv hD
  intro he
  apply hD0
  apply complexify_injective
  exact he.trans complexify_zero.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_mooreDet_affine {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ) :
    HasDerivAt (fun s ↦ mooreDet n (A + s • D)) (mooreDifferential n (A + t • D) D) t := by
  apply hasDerivAt_mooreDet_path
  intro i j
  convert! (hasDerivAt_const t (A i j)).add ((hasDerivAt_id t).smul_const (D i j)) using 1
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_le_of_posSemidef_difference {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : (complexify (B - A)).PosSemidef) :
    mooreDet n A ≤ mooreDet n B := by
  let D := B - A
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (complexify (A + t • D)).PosDef := by
    rw [complexify_add, complexify_real_smul]
    exact hA.add_posSemidef (hD.smul ht.1)
  have hcont : ContinuousOn (fun t ↦ mooreDet n (A + t • D)) (Icc (0 : ℝ) 1) :=
    fun t _ ↦ (hasDerivAt_mooreDet_affine A D t).continuousAt.continuousWithinAt
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1) hcont
    (fun t _ ↦ (hasDerivAt_mooreDet_affine A D t).hasDerivWithinAt)
    (fun t ht ↦ mooreDifferential_nonneg_of_posDef _ _ (hpos t (interior_subset ht)) hD)
  simpa [D] using hm (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) zero_le_one

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_lt_of_posSemidef_difference {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : (complexify (B - A)).PosSemidef) (hBA : B ≠ A) :
    mooreDet n A < mooreDet n B := by
  let D := B - A
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hBA
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (complexify (A + t • D)).PosDef := by
    rw [complexify_add, complexify_real_smul]
    exact hA.add_posSemidef (hD.smul ht.1)
  have hcont : ContinuousOn (fun t ↦ mooreDet n (A + t • D)) (Icc (0 : ℝ) 1) :=
    fun t _ ↦ (hasDerivAt_mooreDet_affine A D t).continuousAt.continuousWithinAt
  have hm := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (0 : ℝ) 1) hcont
    (fun t _ ↦ (hasDerivAt_mooreDet_affine A D t).hasDerivWithinAt)
    (fun t ht ↦ mooreDifferential_pos_of_posDef _ _ (hpos t (interior_subset ht)) hD hD0)
  simpa [D] using hm (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) zero_lt_one

end OAI.OLinearAlgebra.Moore
end
end WrapFile0330

noncomputable section WrapFile0369
open Filter Set
open scoped Topology Matrix ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_log_mooreDet_path {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (D C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D i j) t)
    (hA : (A t).IsHermitian) (hD : D.IsHermitian)
    (hAC : A t * C = 1) (hCA : C * A t = 1) (hdet : OAI.OLinearAlgebra.Moore.mooreDet n (A t) ≠ 0) :
    HasDerivAt (fun s ↦ Real.log (OAI.OLinearAlgebra.Moore.mooreDet n (A s))) (∑ i, ((C * D) i i).re) t := by
  have hd := (OAI.OLinearAlgebra.Moore.hasDerivAt_mooreDet_path n A D t h).log hdet
  rw [OAI.OLinearAlgebra.Moore.mooreDifferential_inverse n (A t) D C hA hD hAC hCA] at hd
  simpa only [mul_div_cancel_left₀ _ hdet] using hd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def mooreLinearization {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (f : CoordinateSpace n 4 → ℝ) (x : CoordinateSpace n 4) : ℝ :=
  OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreLinearization_add_smul {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f g : CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (c : ℝ) (x : CoordinateSpace n 4) :
    mooreLinearization A (fun y ↦ f y + c • g y) x =
      mooreLinearization A f x + c * mooreLinearization A g x := by
  simp only [mooreLinearization, quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hf hg,
    OAI.OLinearAlgebra.Moore.mooreDifferential_add, OAI.OLinearAlgebra.Moore.mooreDifferential_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreLinearization_nonpos_of_localMax {n : ℕ}
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef) (hAC : A x * C = 1) (hCA : C * A x = 1)
    (hdet : 0 ≤ OAI.OLinearAlgebra.Moore.mooreDet n (A x)) (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) :
    mooreLinearization A f x ≤ 0 := by
  have hH := OAI.OLinearAlgebra.Moore.complexify_hessianMap_posSemidef OAI.Analysis.Calculus.Quaternion.fourSlots
    (realHessian_neg_posSemidef_of_localMax hf hmax)
  have h := OAI.OLinearAlgebra.Moore.mooreDifferential_nonneg n (A x) _ C hA hH hAC hCA hdet
  have hn : OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (-realHessian f x) =
      (-1 : ℝ) • quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x := by
    rw [← neg_one_smul ℝ (realHessian f x), OAI.Analysis.Calculus.Quaternion.hessianMap_smul]
    rfl
  rw [hn, OAI.OLinearAlgebra.Moore.mooreDifferential_smul] at h
  unfold mooreLinearization
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_one_pos {n : ℕ} (hn : 1 ≤ n)
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < OAI.OLinearAlgebra.Moore.mooreDet n A) : 0 < OAI.OLinearAlgebra.Moore.mooreDifferential n A 1 := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hC := OAI.OLinearAlgebra.Moore.complexify_inverse_posDef n A C hA hAC
  have ht := (Complex.pos_iff.mp hC.trace_pos).1
  rw [OAI.OLinearAlgebra.Moore.complexify_trace_real] at ht
  rw [OAI.OLinearAlgebra.Moore.mooreDifferential_inverse n A 1 C (OAI.OLinearAlgebra.Moore.isHermitian_of_complexify hA.isHermitian)
    (by simp) hAC hCA, Matrix.mul_one]
  exact mul_pos hdet (by linarith)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreLinearization_norm_sq_pos {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (x : CoordinateSpace n 4) (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef) (hAC : A x * C = 1) (hCA : C * A x = 1)
    (hdet : 0 < OAI.OLinearAlgebra.Moore.mooreDet n (A x)) :
    0 < mooreLinearization A (fun y ↦ ‖y‖ ^ 2) x := by
  rw [mooreLinearization, quaternionHessian_four_norm_sq, OAI.OLinearAlgebra.Moore.mooreDifferential_smul]
  exact mul_pos (by norm_num) (mooreDifferential_one_pos hn (A x) C hA hAC hCA hdet)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_strict_maximum_principle {n : ℕ}
    {A C : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (hA : ∀ x ∈ interior K, (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef)
    (hAC : ∀ x ∈ interior K, A x * C x = 1)
    (hCA : ∀ x ∈ interior K, C x * A x = 1)
    (hdet : ∀ x ∈ interior K, 0 ≤ OAI.OLinearAlgebra.Moore.mooreDet n (A x))
    (hL : ∀ x ∈ interior K, 0 < mooreLinearization A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hf.continuous.continuousOn
  by_cases hyi : y ∈ interior K
  · have hlocal := hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hyi)
    have hnonpos := mooreLinearization_nonpos_of_localMax (C y)
      (hA y hyi) (hAC y hyi) (hCA y hyi) (hdet y hyi) hf hlocal
    exact False.elim (not_lt_of_ge hnonpos (hL y hyi))
  · exact (hmax hx).trans (hbd y hy hyi)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_maximum_principle {n : ℕ} (hn : 1 ≤ n)
    {A C : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (hA : ∀ x ∈ interior K, (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef)
    (hAC : ∀ x ∈ interior K, A x * C x = 1)
    (hCA : ∀ x ∈ interior K, C x * A x = 1)
    (hdet : ∀ x ∈ interior K, 0 < OAI.OLinearAlgebra.Moore.mooreDet n (A x))
    (hL : ∀ x ∈ interior K, 0 ≤ mooreLinearization A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  intro x hx
  let b : CoordinateSpace n 4 → ℝ := fun y ↦ ‖y‖ ^ 2
  have hb : ContDiff ℝ 2 b := contDiff_norm_sq ℝ
  obtain ⟨z, hz, hbmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hb.continuous.continuousOn
  have hε (ε : ℝ) (hε : 0 < ε) : f x + ε * b x ≤ M + ε * b z := by
    apply moore_strict_maximum_principle hK (hf.add (hb.const_smul ε)) hA hAC hCA
      (fun y hy ↦ (hdet y hy).le) ?_ ?_ x hx
    · intro y hy
      rw [mooreLinearization_add_smul A hf hb]
      exact add_pos_of_nonneg_of_pos (hL y hy) (mul_pos hε
        (mooreLinearization_norm_sq_pos hn y (C y) (hA y hy) (hAC y hy) (hCA y hy) (hdet y hy)))
    · intro y hy hyi
      exact add_le_add (hbd y hy hyi) (mul_le_mul_of_nonneg_left (hbmax hy) hε.le)
  have ht : Tendsto (fun ε : ℝ ↦ f x + ε * b x - (M + ε * b z))
      (𝓝[>] 0) (𝓝 (f x - M)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x + ε * b x - (M + ε * b z)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ ε : ℝ in 𝓝[>] 0, f x + ε * b x - (M + ε * b z) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hpos
    exact sub_nonpos.mpr (hε ε hpos)
  have := le_of_tendsto ht hle
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_dirichlet_comparison {n : ℕ} (hn : 1 ≤ n)
    {A C : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f g : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hA : ∀ x ∈ interior K, (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef)
    (hAC : ∀ x ∈ interior K, A x * C x = 1)
    (hCA : ∀ x ∈ interior K, C x * A x = 1)
    (hdet : ∀ x ∈ interior K, 0 < OAI.OLinearAlgebra.Moore.mooreDet n (A x))
    (hL : ∀ x ∈ interior K, mooreLinearization A g x ≤ mooreLinearization A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ g x) : ∀ x ∈ K, f x ≤ g x := by
  have hd : ∀ x ∈ K, (fun y ↦ f y + (-1 : ℝ) • g y) x ≤ 0 := by
    apply moore_maximum_principle hn hK (hf.add (hg.const_smul (-1 : ℝ))) hA hAC hCA hdet
    · intro x hx
      rw [mooreLinearization_add_smul A hf hg]
      linarith [hL x hx]
    · intro x hx hxi
      simpa only [neg_smul, one_smul, ← sub_eq_add_neg, sub_nonpos] using hbd x hx hxi
  intro x hx
  simpa only [neg_smul, one_smul, ← sub_eq_add_neg, sub_nonpos] using hd x hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_dirichlet_uniqueness {n : ℕ} (hn : 1 ≤ n)
    {A C : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f g : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hA : ∀ x ∈ interior K, (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef)
    (hAC : ∀ x ∈ interior K, A x * C x = 1)
    (hCA : ∀ x ∈ interior K, C x * A x = 1)
    (hdet : ∀ x ∈ interior K, 0 < OAI.OLinearAlgebra.Moore.mooreDet n (A x))
    (hL : ∀ x ∈ interior K, mooreLinearization A f x = mooreLinearization A g x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x = g x) : EqOn f g K := by
  have hfg := moore_dirichlet_comparison hn hK hf hg hA hAC hCA hdet
    (fun x hx ↦ (hL x hx).ge) (fun x hx hxi ↦ (hbd x hx hxi).le)
  have hgf := moore_dirichlet_comparison hn hK hg hf hA hAC hCA hdet
    (fun x hx ↦ (hL x hx).le) (fun x hx hxi ↦ (hbd x hx hxi).ge)
  exact fun x hx ↦ le_antisymm (hfg x hx) (hgf x hx)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0369

noncomputable section WrapFile0331
noncomputable section

namespace OAI.OLinearAlgebra.Moore

open Matrix Set Filter
open scoped MatrixOrder ComplexOrder Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_add_pos_identity {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosSemidef) {t : ℝ} (ht : 0 < t) :
    (complexify (A + t • 1)).PosDef := by
  rw [complexify_add, complexify_real_smul, complexify_one]
  exact Matrix.PosDef.posSemidef_add hA (Matrix.PosDef.one.smul ht)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_nonneg_of_complexify_posSemidef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosSemidef) : 0 ≤ mooreDet n A := by
  have hc := (hasDerivAt_mooreDet_affine A 1 0).continuousAt
  have ht : Tendsto (fun t : ℝ ↦ mooreDet n (A + t • 1)) (𝓝[>] 0)
      (𝓝 (mooreDet n (A + (0 : ℝ) • 1))) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ mooreDet n (A + t • 1) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (mooreDet_pos_of_complexify_posDef _ (complexify_add_pos_identity A hA ht)).le
  simpa only [zero_smul, add_zero] using ge_of_tendsto ht hpos

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_skewComplexify_entry {n : ℕ} (i j : Fin n × Fin 2) :
    Continuous (fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ skewComplexify A i j) := by
  exact (skewQuaternionEntryCLM i.2 j.2).continuous.comp
    ((continuous_apply j.1).comp (continuous_apply i.1))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_mooreDet (n : ℕ) : Continuous (mooreDet n) := by
  unfold mooreDet pfaffian
  apply Complex.continuous_re.comp
  apply continuous_const.mul
  apply continuous_finsetSum
  intro σ _
  apply continuous_const.mul
  apply continuous_finsetProd
  intro i _
  exact continuous_skewComplexify_entry (σ (i, 0)) (σ (i, 1))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_mooreDifferential (n : ℕ) :
    Continuous (fun p : Matrix (Fin n) (Fin n) (Quaternion ℝ) ×
      Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ mooreDifferential n p.1 p.2) := by
  unfold mooreDifferential pfaffianDifferential
  apply Complex.continuous_re.comp
  apply continuous_const.mul
  apply continuous_finsetSum
  intro σ _
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  apply Continuous.mul
  · apply continuous_finsetProd
    intro j _
    exact (continuous_skewComplexify_entry (σ (j, 0)) (σ (j, 1))).comp continuous_fst
  · exact (continuous_skewComplexify_entry (σ (i, 0)) (σ (i, 1))).comp continuous_snd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_nonneg_of_posSemidef {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosSemidef) (hD : (complexify D).PosSemidef) :
    0 ≤ mooreDifferential n A D := by
  have hi : Continuous (fun t : ℝ ↦
      (A + t • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)), D)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
  have hc : Continuous (fun t : ℝ ↦ mooreDifferential n (A + t • 1) D) :=
    (continuous_mooreDifferential n).comp
      (f := fun t : ℝ ↦ (A + t • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)), D)) hi
  have ht : Tendsto (fun t : ℝ ↦ mooreDifferential n (A + t • 1) D) (𝓝[>] 0)
      (𝓝 (mooreDifferential n (A + (0 : ℝ) • 1) D)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ mooreDifferential n (A + t • 1) D := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mooreDifferential_nonneg_of_posDef _ _ (complexify_add_pos_identity A hA ht) hD
  simpa only [zero_smul, add_zero] using ge_of_tendsto ht hpos

end OAI.OLinearAlgebra.Moore
end
end WrapFile0331

noncomputable section WrapFile0371
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_realHessian {n s : ℕ} {f : CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (realHessian f) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := h1.fderiv_right (by norm_num)
  unfold realHessian
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (h2.continuous.clm_apply continuous_const).clm_apply continuous_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_quaternionHessian {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (quaternionHessian e f) := by
  have hH := continuous_realHessian hf
  unfold quaternionHessian OAI.Analysis.Calculus.Quaternion.hessianMap
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  apply continuous_finsetSum
  intro α _
  apply continuous_finsetSum
  intro β _
  exact (((continuous_apply (b, β)).comp ((continuous_apply (a, α)).comp hH))).smul continuous_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_mooreHessian {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun x ↦ OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian e f x)) :=
  (OAI.OLinearAlgebra.Moore.continuous_mooreDet n).comp (continuous_quaternionHessian e hf)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_mooreAffineDifferential {X : Type*} [TopologicalSpace X]
    {n : ℕ} (A R : X → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : Continuous A) (hR : Continuous R) :
    Continuous (fun p : X × ℝ ↦ ‖OAI.OLinearAlgebra.Moore.mooreDifferential n (A p.1 + p.2 • R p.1) (R p.1)‖) := by
  have hc : Continuous (fun p : X × ℝ ↦ (A p.1 + p.2 • R p.1, R p.1)) := by fun_prop
  exact ((OAI.OLinearAlgebra.Moore.continuous_mooreDifferential n).comp
    (f := fun p : X × ℝ ↦ (A p.1 + p.2 • R p.1, R p.1)) hc).norm

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0371

noncomputable section WrapFile0370
open Filter Set
open scoped Topology Matrix ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_gap_posDef {n : ℕ}
    {f g : CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {ε : ℝ} (hε : 0 < ε) {x : CoordinateSpace n 4}
    (hmax : IsLocalMax (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • ‖y‖ ^ 2) x) :
    (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x - quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef := by
  let F : CoordinateSpace n 4 → ℝ := fun y ↦ (f y + (-1 : ℝ) • g y) + ε • ‖y‖ ^ 2
  have hb : ContDiff ℝ 2 (fun y : CoordinateSpace n 4 ↦ ‖y‖ ^ 2) := contDiff_norm_sq ℝ
  have hF : ContDiff ℝ 2 F := (hf.add (hg.const_smul (-1 : ℝ))).add (hb.const_smul ε)
  have hN := OAI.OLinearAlgebra.Moore.complexify_hessianMap_posSemidef OAI.Analysis.Calculus.Quaternion.fourSlots
    (realHessian_neg_posSemidef_of_localMax hF hmax)
  have hn : OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (-realHessian F x) = -quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots F x := by
    rw [← neg_one_smul ℝ (realHessian F x), OAI.Analysis.Calculus.Quaternion.hessianMap_smul]
    simp only [quaternionHessian, neg_one_smul]
  rw [hn] at hN
  have hHF : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots F x =
      quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x + (-1 : ℝ) • quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x +
        (8 * ε) • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) := by
    dsimp only [F]
    rw [quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots (hf.add (hg.const_smul (-1 : ℝ))) hb,
      quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hf hg, quaternionHessian_four_norm_sq, smul_smul]
    congr 1
    congr 1
    ring
  have hgap : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x - quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x =
      -quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots F x +
        (8 * ε) • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) := by
    rw [hHF]
    module
  rw [hgap, OAI.OLinearAlgebra.Moore.complexify_add, OAI.OLinearAlgebra.Moore.complexify_real_smul, OAI.OLinearAlgebra.Moore.complexify_one]
  exact Matrix.PosDef.posSemidef_add hN (Matrix.PosDef.one.smul (by positivity : 0 < 8 * ε))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionic_dirichlet_comparison {n : ℕ} (hn : 1 ≤ n)
    {f g : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfpos : ∀ x ∈ interior K, (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hdet : ∀ x ∈ interior K,
      OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x) ≤ OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ g x) : ∀ x ∈ K, f x ≤ g x := by
  intro x hx
  let b : CoordinateSpace n 4 → ℝ := fun y ↦ ‖y‖ ^ 2
  have hb : ContDiff ℝ 2 b := contDiff_norm_sq ℝ
  obtain ⟨z, hz, hbmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hb.continuous.continuousOn
  have hε (ε : ℝ) (hε : 0 < ε) : f x - g x + ε * b x ≤ ε * b z := by
    let F : CoordinateSpace n 4 → ℝ := fun y ↦ (f y + (-1 : ℝ) • g y) + ε • b y
    have hF : ContDiff ℝ 2 F := (hf.add (hg.const_smul (-1 : ℝ))).add (hb.const_smul ε)
    obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hF.continuous.continuousOn
    by_cases hyi : y ∈ interior K
    · have hlocal := hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hyi)
      have hgap := quaternionHessian_gap_posDef hf hg hε hlocal
      have hne : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y ≠ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f y := by
        intro heq
        have hd := hgap.diag_pos (i := ((⟨0, by omega⟩ : Fin n), (0 : Fin 2)))
        have hr := (Complex.pos_iff.mp hd).1
        simp [heq, OAI.OLinearAlgebra.Moore.complexify, OAI.OLinearAlgebra.Moore.quaternionMatrix] at hr
      have hlt := OAI.OLinearAlgebra.Moore.mooreDet_lt_of_posSemidef_difference
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f y) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)
        (hfpos y hyi) hgap.posSemidef hne
      exact False.elim (not_lt_of_ge (hdet y hyi) hlt)
    · have hxy := hmax hx
      have hboundary := hbd y hy hyi
      have hbb := mul_le_mul_of_nonneg_left (hbmax hy) hε.le
      change f x + (-1 : ℝ) * g x + ε * b x ≤ f y + (-1 : ℝ) * g y + ε * b y at hxy
      linarith
  have ht : Tendsto (fun ε : ℝ ↦ f x - g x + ε * b x - ε * b z)
      (𝓝[>] 0) (𝓝 (f x - g x)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x - g x + ε * b x - ε * b z) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ ε : ℝ in 𝓝[>] 0, f x - g x + ε * b x - ε * b z ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hpos
    exact sub_nonpos.mpr (hε ε hpos)
  have := le_of_tendsto ht hle
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionic_dirichlet_uniqueness {n : ℕ} (hn : 1 ≤ n)
    {f g : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfpos : ∀ x ∈ interior K, (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hgpos : ∀ x ∈ interior K, (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x)).PosDef)
    (hdet : ∀ x ∈ interior K,
      OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x) = OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x))
    (hbd : ∀ x ∈ K, x ∉ interior K → f x = g x) : EqOn f g K := by
  have hfg := quaternionic_dirichlet_comparison hn hK hf hg hfpos
    (fun x hx ↦ (hdet x hx).ge) (fun x hx hxi ↦ (hbd x hx hxi).le)
  have hgf := quaternionic_dirichlet_comparison hn hK hg hf hgpos
    (fun x hx ↦ (hdet x hx).le) (fun x hx hxi ↦ (hbd x hx hxi).ge)
  exact fun x hx ↦ le_antisymm (hfg x hx) (hgf x hx)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0370

noncomputable section WrapFile0372
open Set
open scoped Matrix ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_add_smul_lower {n : ℕ}
    (A R : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosSemidef) (hR : (OAI.OLinearAlgebra.Moore.complexify R).PosDef)
    {b : ℝ} (hb : 0 < b) : b ^ n * OAI.OLinearAlgebra.Moore.mooreDet n R ≤ OAI.OLinearAlgebra.Moore.mooreDet n (A + b • R) := by
  have hbR : (OAI.OLinearAlgebra.Moore.complexify (b • R)).PosDef := by
    rw [OAI.OLinearAlgebra.Moore.complexify_real_smul]
    exact hR.smul hb
  have h := OAI.OLinearAlgebra.Moore.mooreDet_le_of_posSemidef_difference (b • R) (A + b • R) hbR (by simpa using hA)
  simpa only [OAI.OLinearAlgebra.Moore.mooreDet_smul] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_barrier_matrix_posDef {n : ℕ}
    (A R : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosSemidef) (hR : (OAI.OLinearAlgebra.Moore.complexify R).PosDef)
    {b : ℝ} (hb : 0 < b) : (OAI.OLinearAlgebra.Moore.complexify (A + b • R)).PosDef := by
  rw [OAI.OLinearAlgebra.Moore.complexify_add, OAI.OLinearAlgebra.Moore.complexify_real_smul]
  exact Matrix.PosDef.posSemidef_add hA (hR.smul hb)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_large_moore_barrier {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 1 ≤ n) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (A R : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (F : X → ℝ)
    (hA : ∀ x ∈ K, (OAI.OLinearAlgebra.Moore.complexify (A x)).PosSemidef)
    (hR : ∀ x ∈ K, (OAI.OLinearAlgebra.Moore.complexify (R x)).PosDef)
    (hRcont : ContinuousOn (fun x ↦ OAI.OLinearAlgebra.Moore.mooreDet n (R x)) K) (hF : ContinuousOn F K) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ x ∈ K, F x < OAI.OLinearAlgebra.Moore.mooreDet n (A x + b • R x) := by
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hKne hRcont
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hKne hF
  let d : ℝ := OAI.OLinearAlgebra.Moore.mooreDet n (R y)
  have hd : 0 < d := OAI.OLinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef (R y) (hR y hy)
  let b : ℝ := max 1 ((F z + 1) / d)
  have hb : 1 ≤ b := le_max_left _ _
  have hbpos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hbd : F z < b * d := by
    have h := mul_le_mul_of_nonneg_right (le_max_right 1 ((F z + 1) / d)) hd.le
    change (F z + 1) / d * d ≤ b * d at h
    rw [div_mul_cancel₀ _ hd.ne'] at h
    linarith
  have hbpow : b ≤ b ^ n := le_self_pow₀ hb (by omega)
  refine ⟨b, hb, ?_⟩
  intro x hx
  calc
    F x ≤ F z := hmax hx
    _ < b * d := hbd
    _ ≤ b ^ n * OAI.OLinearAlgebra.Moore.mooreDet n (R x) :=
      mul_le_mul hbpow (hmin hx) hd.le (pow_nonneg hbpos.le _)
    _ ≤ OAI.OLinearAlgebra.Moore.mooreDet n (A x + b • R x) := mooreDet_add_smul_lower (A x) (R x) (hA x hx) (hR x hx) hbpos

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_small_moore_barrier {X : Type*} [TopologicalSpace X]
    {n : ℕ} {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (A R : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (F : X → ℝ)
    (hzero : ∀ x ∈ K, OAI.OLinearAlgebra.Moore.mooreDet n (A x) = 0)
    (hF : ContinuousOn F K) (hFpos : ∀ x ∈ K, 0 < F x)
    (hD : ContinuousOn (fun p : X × ℝ ↦
      ‖OAI.OLinearAlgebra.Moore.mooreDifferential n (A p.1 + p.2 • R p.1) (R p.1)‖) (K ×ˢ Icc 0 1)) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ x ∈ K, OAI.OLinearAlgebra.Moore.mooreDet n (A x + b • R x) < F x := by
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hKne hF
  obtain ⟨p, hp, hmax⟩ := (hK.prod (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))).exists_isMaxOn
    (hKne.prod (nonempty_Icc.mpr zero_le_one)) hD
  let d : ℝ := F y
  let C : ℝ := ‖OAI.OLinearAlgebra.Moore.mooreDifferential n (A p.1 + p.2 • R p.1) (R p.1)‖ + 1
  have hd : 0 < d := hFpos y hy
  have hC : 0 < C := by dsimp [C]; positivity
  have hbound : ∀ x ∈ K, ∀ t ∈ Ico (0 : ℝ) 1,
      ‖OAI.OLinearAlgebra.Moore.mooreDifferential n (A x + t • R x) (R x)‖ ≤ C := by
    intro x hx t ht
    have h := hmax (show (x, t) ∈ K ×ˢ Icc 0 1 from ⟨hx, ht.1, ht.2.le⟩)
    exact h.trans (by dsimp [C]; linarith)
  let b : ℝ := min (1 / 2) (d / (2 * (C + 1)))
  have hbpos : 0 < b := by dsimp [b]; positivity
  have hble : b ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hCb : C * b < d := by
    have hbsecond : b ≤ d / (2 * (C + 1)) := min_le_right _ _
    have hmul := (le_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).mp hbsecond
    nlinarith
  refine ⟨b, hbpos, hble, ?_⟩
  intro x hx
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ OAI.OLinearAlgebra.Moore.mooreDet n (A x + s • R x))
        (OAI.OLinearAlgebra.Moore.mooreDifferential n (A x + t • R x) (R x)) (Icc (0 : ℝ) 1) t := by
    intro t ht
    exact (OAI.OLinearAlgebra.Moore.hasDerivAt_mooreDet_affine (A x) (R x) t).hasDerivWithinAt
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hder (hbound x hx) b ⟨hbpos.le, hble⟩
  simp only [zero_smul, add_zero, hzero x hx, sub_zero, Real.norm_eq_abs] at hmv
  calc
    OAI.OLinearAlgebra.Moore.mooreDet n (A x + b • R x) ≤ |OAI.OLinearAlgebra.Moore.mooreDet n (A x + b • R x)| := le_abs_self _
    _ ≤ C * b := hmv
    _ < d := hCb
    _ ≤ F x := hmin hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_moore_barriers {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 1 ≤ n) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (A R : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (F : X → ℝ)
    (hAc : Continuous A) (hRc : Continuous R) (hF : Continuous F)
    (hA : ∀ x ∈ K, (OAI.OLinearAlgebra.Moore.complexify (A x)).PosSemidef)
    (hR : ∀ x ∈ K, (OAI.OLinearAlgebra.Moore.complexify (R x)).PosDef)
    (hzero : ∀ x ∈ K, OAI.OLinearAlgebra.Moore.mooreDet n (A x) = 0) (hFpos : ∀ x ∈ K, 0 < F x) :
    ∃ b B : ℝ, 0 < b ∧ b ≤ B ∧ ∀ x ∈ K,
      OAI.OLinearAlgebra.Moore.mooreDet n (A x + b • R x) < F x ∧ F x < OAI.OLinearAlgebra.Moore.mooreDet n (A x + B • R x) := by
  have hr : ContinuousOn (fun x ↦ OAI.OLinearAlgebra.Moore.mooreDet n (R x)) K :=
    ((OAI.OLinearAlgebra.Moore.continuous_mooreDet n).comp hRc).continuousOn
  obtain ⟨B, hB, hlarge⟩ := exists_uniform_large_moore_barrier hn hK hKne A R F hA hR hr hF.continuousOn
  obtain ⟨b, hb, hb1, hsmall⟩ := exists_uniform_small_moore_barrier hK hKne A R F hzero
    hF.continuousOn hFpos (continuous_mooreAffineDifferential A R hAc hRc).continuousOn
  exact ⟨b, B, hb, hb1.trans hB, fun x hx ↦ ⟨hsmall x hx, hlarge x hx⟩⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionic_dirichlet_solution_barriers {n : ℕ} (hn : 1 ≤ n)
    {K : Set (CoordinateSpace n 4)} (hK : IsCompact K) (hKne : K.Nonempty)
    {B₀ r u : CoordinateSpace n 4 → ℝ} (hB₀ : ContDiff ℝ 2 B₀)
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u)
    (F : CoordinateSpace n 4 → ℝ) (hF : Continuous F)
    (hA : ∀ x ∈ K, (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hR : ∀ x ∈ K, (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hzero : ∀ x ∈ K, OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hFpos : ∀ x ∈ K, 0 < F x)
    (husol : ∀ x ∈ interior K,
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef)
    (heq : ∀ x ∈ interior K,
      OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x)
    (hrbd : ∀ x ∈ K, x ∉ interior K → r x = 0)
    (hubd : ∀ x ∈ K, x ∉ interior K → u x = 0) :
    ∃ b B : ℝ, 0 < b ∧ b ≤ B ∧ ∀ x ∈ K, B * r x ≤ u x ∧ u x ≤ b * r x := by
  obtain ⟨b, B, hb, hbB, hbounds⟩ := exists_uniform_moore_barriers hn hK hKne
    (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r) F
    (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hB₀) (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hr)
    hF hA hR hzero hFpos
  have hB : 0 < B := hb.trans_le hbB
  have hlower : ∀ x ∈ K, B₀ x + B • r x ≤ B₀ x + u x := by
    apply quaternionic_dirichlet_comparison hn hK (hB₀.add (hr.const_smul B)) (hB₀.add hu)
    · intro x hx
      rw [quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact moore_barrier_matrix_posDef _ _ (hA x (interior_subset hx))
        (hR x (interior_subset hx)) hB
    · intro x hx
      rw [heq x hx, quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact (hbounds x (interior_subset hx)).2.le
    · intro x hx hxi
      simp [hrbd x hx hxi, hubd x hx hxi]
  have hupper : ∀ x ∈ K, B₀ x + u x ≤ B₀ x + b • r x := by
    apply quaternionic_dirichlet_comparison hn hK (hB₀.add hu) (hB₀.add (hr.const_smul b)) husol
    · intro x hx
      rw [heq x hx, quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact (hbounds x (interior_subset hx)).1.le
    · intro x hx hxi
      simp [hrbd x hx hxi, hubd x hx hxi]
  refine ⟨b, B, hb, hbB, ?_⟩
  intro x hx
  constructor
  · simpa only [smul_eq_mul, add_le_add_iff_left] using hlower x hx
  · simpa only [smul_eq_mul, add_le_add_iff_left] using hupper x hx

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0372

noncomputable section WrapFile0332
noncomputable section

namespace OAI.OLinearAlgebra.Moore

open Matrix OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionDualVector (L : Quaternion ℝ →ₗ[ℝ] ℝ) : Quaternion ℝ :=
  ⟨L 1, L ⟨0, 1, 0, 0⟩, L ⟨0, 0, 1, 0⟩, L ⟨0, 0, 0, 1⟩⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionDualVector_apply (L : Quaternion ℝ →ₗ[ℝ] ℝ) (q : Quaternion ℝ) :
    (star (quaternionDualVector L) * q).re = L q := by
  have hq : q = q.re • (1 : Quaternion ℝ) + q.imI • ⟨0, 1, 0, 0⟩ +
      q.imJ • ⟨0, 0, 1, 0⟩ + q.imK • ⟨0, 0, 0, 1⟩ := by
    ext <;> simp
  have hL : L q = q.re * L 1 + q.imI * L ⟨0, 1, 0, 0⟩ +
      q.imJ * L ⟨0, 0, 1, 0⟩ + q.imK * L ⟨0, 0, 0, 1⟩ := by
    conv_lhs => rw [hq]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hL]
  simp [quaternionDualVector]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionEntryLinear {n : ℕ} (i j : Fin n) :
    Quaternion ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) (Quaternion ℝ) where
  toFun := Matrix.single i j
  map_add' := Matrix.single_add i j
  map_smul' := fun c q ↦ (Matrix.smul_single c i j q).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def mooreDifferentialLinear (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →ₗ[ℝ] ℝ where
  toFun := mooreDifferential n A
  map_add' := mooreDifferential_add n A
  map_smul' := fun c D ↦ mooreDifferential_smul n c A D

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def rawCofactor (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  fun i j ↦ star (quaternionDualVector ((mooreDifferentialLinear n A).comp
    (quaternionEntryLinear j i)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def realTrace {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : ℝ := A.trace.re

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternion_re_sum {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    (s.sum f).re = s.sum (fun i ↦ (f i).re) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realTrace_mul_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (A * B) = realTrace (B * A) := by
  change (∑ i, (A * B) i i).re = (∑ i, (B * A) i i).re
  simpa only [quaternion_re_sum] using quaternionRealTrace_mul_comm n A B

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realTrace_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace Aᴴ = realTrace A := by
  simp [realTrace, Matrix.trace_conjTranspose]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realTrace_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (A + B) = realTrace A + realTrace B := by simp [realTrace]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realTrace_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (c • A) = c * realTrace A := by simp [realTrace]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem rawCofactor_pairing (n : ℕ) (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (rawCofactor n A * D) = mooreDifferential n A D := by
  change (∑ i, (rawCofactor n A * D) i i).re = mooreDifferentialLinear n A D
  conv_rhs => rw [Matrix.matrix_eq_sum_single D]
  simp only [map_sum, quaternion_re_sum, Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact quaternionDualVector_apply ((mooreDifferentialLinear n A).comp (quaternionEntryLinear i j))
    (D i j)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def mooreCofactor (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  (1 / 2 : ℝ) • (rawCofactor n A + (rawCofactor n A)ᴴ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreCofactor_isHermitian (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : (mooreCofactor n A).IsHermitian := by
  rw [Matrix.IsHermitian, mooreCofactor, quaternionMatrix_conjTranspose_real_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realTrace_star_left {n : ℕ} (C D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : D.IsHermitian) : realTrace (Cᴴ * D) = realTrace (C * D) := by
  have hDe : Dᴴ = D := hD
  calc
    realTrace (Cᴴ * D) = realTrace (D * C)ᴴ := by rw [Matrix.conjTranspose_mul, hDe]
    _ = realTrace (D * C) := realTrace_conjTranspose _
    _ = realTrace (C * D) := realTrace_mul_comm _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreCofactor_pairing (n : ℕ) (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : D.IsHermitian) : realTrace (mooreCofactor n A * D) = mooreDifferential n A D := by
  rw [mooreCofactor, Matrix.smul_mul, Matrix.add_mul, realTrace_smul, realTrace_add,
    realTrace_star_left _ _ hD, rawCofactor_pairing]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternion_re_mul_comm (p q : Quaternion ℝ) : (p * q).re = (q * p).re := by
  simp only [Quaternion.re_mul]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realTrace_mul_outer {n : ℕ} (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (z : Fin n → Quaternion ℝ) : realTrace (C * OAI.Analysis.Calculus.Quaternion.outer z) = (OAI.Analysis.PDE.Dirichlet.quaternionForm C z).re := by
  change (∑ i, (C * OAI.Analysis.Calculus.Quaternion.outer z) i i).re = (∑ i, ∑ j, star (z i) * C i j * z j).re
  simp only [Matrix.mul_apply, OAI.Analysis.Calculus.Quaternion.outer, quaternion_re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simpa only [mul_assoc] using quaternion_re_mul_comm (C i j * z j) (star (z i))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_outer_posSemidef {n : ℕ} (z : Fin n → Quaternion ℝ) :
    (complexify (OAI.Analysis.Calculus.Quaternion.outer z)).PosSemidef :=
  (complexify_posSemidef_iff (OAI.Analysis.Calculus.Quaternion.outer_isHermitian z)).mpr (OAI.Analysis.PDE.Dirichlet.quaternionForm_outer_nonneg z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreCofactor_posSemidef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (complexify A).PosSemidef) :
    (complexify (mooreCofactor n A)).PosSemidef := by
  apply (complexify_posSemidef_iff (mooreCofactor_isHermitian n A)).mpr
  intro z
  rw [← realTrace_mul_outer, mooreCofactor_pairing n A (OAI.Analysis.Calculus.Quaternion.outer z) (OAI.Analysis.Calculus.Quaternion.outer_isHermitian z)]
  exact mooreDifferential_nonneg_of_posSemidef A (OAI.Analysis.Calculus.Quaternion.outer z) hA (complexify_outer_posSemidef z)

end OAI.OLinearAlgebra.Moore
end
end WrapFile0332

noncomputable section WrapFile0373
open Set
open scoped ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_maximum_principle_posDef {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (hA : ∀ x ∈ interior K, (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x ∈ interior K, 0 ≤ mooreLinearization A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  classical
  have hi : ∀ x, ∃ C : Matrix (Fin n) (Fin n) (Quaternion ℝ),
      x ∈ interior K → A x * C = 1 ∧ C * A x = 1 := by
    intro x
    by_cases hx : x ∈ interior K
    · obtain ⟨C, hC⟩ := OAI.OLinearAlgebra.Moore.exists_quaternion_inverse_of_complexify_posDef (A x) (hA x hx)
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ (hx h).elim⟩
  choose C hC using hi
  exact moore_maximum_principle hn hK hf hA
    (fun x hx ↦ (hC x hx).1) (fun x hx ↦ (hC x hx).2)
    (fun x hx ↦ OAI.OLinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef (A x) (hA x hx)) hL hbd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_const {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (c : ℝ) (x : CoordinateSpace n s) : quaternionHessian e (fun _ ↦ c) x = 0 := by
  unfold quaternionHessian realHessian OAI.Analysis.Calculus.Quaternion.hessianMap
  funext a b
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_smul {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (x : CoordinateSpace n s) :
    quaternionHessian e (fun y ↦ c • f y) x = c • quaternionHessian e f x := by
  simpa only [zero_add, quaternionHessian_const] using
    quaternionHessian_add_smul e (show ContDiff ℝ 2 (fun _ : CoordinateSpace n s ↦ (0 : ℝ)) from contDiff_const) hf c x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreLinearization_smul {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f : CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (x : CoordinateSpace n 4) :
    mooreLinearization A (fun y ↦ c • f y) x = c * mooreLinearization A f x := by
  simp only [mooreLinearization, quaternionHessian_smul OAI.Analysis.Calculus.Quaternion.fourSlots hf, OAI.OLinearAlgebra.Moore.mooreDifferential_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_linearized_barrier_estimate {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f r : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)} {M c : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hr : ContDiff ℝ 2 r)
    (hA : ∀ x ∈ interior K, (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x ∈ interior K, |mooreLinearization A f x| ≤ c * mooreLinearization A r x)
    (hbd : ∀ x ∈ K, x ∉ interior K → |f x| ≤ M)
    (hrbd : ∀ x ∈ K, x ∉ interior K → r x = 0) :
    ∀ x ∈ K, |f x| ≤ M - c * r x := by
  have hp : ∀ x ∈ K, f x + c • r x ≤ M := by
    apply moore_maximum_principle_posDef hn hK (hf.add (hr.const_smul c)) hA
    · intro x hx
      rw [mooreLinearization_add_smul A hf hr]
      have := (abs_le.mp (hL x hx)).1
      linarith
    · intro x hx hxi
      simpa only [hrbd x hx hxi, smul_zero, add_zero] using (le_abs_self (f x)).trans (hbd x hx hxi)
  have hm : ∀ x ∈ K, (-1 : ℝ) • f x + c • r x ≤ M := by
    apply moore_maximum_principle_posDef hn hK ((hf.const_smul (-1 : ℝ)).add (hr.const_smul c)) hA
    · intro x hx
      rw [mooreLinearization_add_smul A (hf.const_smul (-1 : ℝ)) hr,
        mooreLinearization_smul A hf]
      have := (abs_le.mp (hL x hx)).2
      linarith
    · intro x hx hxi
      simpa only [hrbd x hx hxi, smul_zero, add_zero, neg_smul, one_smul]
        using (neg_le_abs (f x)).trans (hbd x hx hxi)
  intro x hx
  have hp' := hp x hx
  have hm' := hm x hx
  simp only [smul_eq_mul] at hp' hm'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_linearized_upper_estimate {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f r : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)} {M c : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hr : ContDiff ℝ 2 r)
    (hA : ∀ x ∈ interior K, (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x ∈ interior K, -c * mooreLinearization A r x ≤ mooreLinearization A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M)
    (hrbd : ∀ x ∈ K, x ∉ interior K → r x = 0) :
    ∀ x ∈ K, f x ≤ M - c * r x := by
  have hp : ∀ x ∈ K, f x + c • r x ≤ M := by
    apply moore_maximum_principle_posDef hn hK (hf.add (hr.const_smul c)) hA
    · intro x hx
      rw [mooreLinearization_add_smul A hf hr]
      have := hL x hx
      linarith
    · intro x hx hxi
      simpa only [hrbd x hx hxi, smul_zero, add_zero] using hbd x hx hxi
  intro x hx
  have := hp x hx
  simp only [smul_eq_mul] at this
  linarith

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0373

noncomputable section WrapFile0374
open Filter Set
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

section Directional
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def directionalDerivative (f : E → F) (v : E) (x : E) : F := fderiv ℝ f x v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_directionalDerivative {f : E → F} {m n : WithTop ENat}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (v : E) :
    ContDiff ℝ m (directionalDerivative f v) :=
  (hf.fderiv_right hmn).clm_apply contDiff_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem directionalDerivative_twice {f : E → F} (hf : ContDiff ℝ 2 f) (v w x : E) :
    directionalDerivative (directionalDerivative f w) v x =
      fderiv ℝ (fderiv ℝ f) x v w := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  unfold directionalDerivative
  rw [fderiv_clm_apply (hD x) (differentiableAt_const w)]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem directionalDerivative_comm {f : E → F} (hf : ContDiff ℝ 2 f) (v w x : E) :
    directionalDerivative (directionalDerivative f w) v x =
      directionalDerivative (directionalDerivative f v) w x := by
  rw [directionalDerivative_twice hf, directionalDerivative_twice hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem directionalDerivative_triple_comm {f : E → F} (hf : ContDiff ℝ 3 f) (v i j x : E) :
    directionalDerivative (directionalDerivative (directionalDerivative f j) i) v x =
      directionalDerivative (directionalDerivative (directionalDerivative f v) j) i x := by
  have hj : ContDiff ℝ 2 (directionalDerivative f j) := contDiff_directionalDerivative hf (by norm_num) j
  rw [directionalDerivative_comm hj]
  have heq : directionalDerivative (directionalDerivative f j) v =
      directionalDerivative (directionalDerivative f v) j := by
    funext y
    exact directionalDerivative_comm (hf.of_le (by norm_num)) v j y
  rw [heq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_directional_path {f : E → F} (hf : Differentiable ℝ f) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (directionalDerivative f v (x + t • v)) t := by
  have hl : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using (((hasDerivAt_id t).smul_const v).const_add x)
  exact (hf (x + t • v)).hasFDerivAt.comp_hasDerivAt t hl

end Directional

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realHessian_eq_directional {n s : ℕ} {f : CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 2 f) (x : CoordinateSpace n s) (i j : Fin n × Fin s) :
    realHessian f x i j = directionalDerivative
      (directionalDerivative f (coordinateVector j)) (coordinateVector i) x :=
  (directionalDerivative_twice hf _ _ _).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_realHessian_path {n s : ℕ} {f : CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 3 f) (x v : CoordinateSpace n s) (t : ℝ) (i j : Fin n × Fin s) :
    HasDerivAt (fun a : ℝ ↦ realHessian f (x + a • v) i j)
      (realHessian (directionalDerivative f v) (x + t • v) i j) t := by
  have hj : ContDiff ℝ 2 (directionalDerivative f (coordinateVector j)) :=
    contDiff_directionalDerivative hf (by norm_num) _
  have hji : ContDiff ℝ 1 (directionalDerivative (directionalDerivative f (coordinateVector j)) (coordinateVector i)) :=
    contDiff_directionalDerivative hj (by norm_num) _
  have hpath := hasDerivAt_directional_path (hji.differentiable (by norm_num)) x v t
  rw [directionalDerivative_triple_comm hf] at hpath
  have hv : ContDiff ℝ 2 (directionalDerivative f v) := contDiff_directionalDerivative hf (by norm_num) v
  simpa only [realHessian_eq_directional (hf.of_le (by norm_num)), realHessian_eq_directional hv] using hpath

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_quaternionHessian_path {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 3 f) (x v : CoordinateSpace n s)
    (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun a : ℝ ↦ quaternionHessian e f (x + a • v) i j)
      (quaternionHessian e (directionalDerivative f v) (x + t • v) i j) t := by
  unfold quaternionHessian OAI.Analysis.Calculus.Quaternion.hessianMap
  convert HasDerivAt.sum
    (u := Finset.univ) (fun α _ ↦ HasDerivAt.sum (u := Finset.univ)
      (fun β _ ↦ (hasDerivAt_realHessian_path hf x v t (i, α) (j, β)).smul_const (e α * star (e β)))) using 1
  funext a
  simp only [Finset.sum_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_mooreHessian_path {n : ℕ} {f : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) (x v : CoordinateSpace n 4) (t : ℝ) :
    HasDerivAt (fun a : ℝ ↦ OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f (x + a • v)))
      (mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f) (directionalDerivative f v) (x + t • v)) t :=
  OAI.OLinearAlgebra.Moore.hasDerivAt_mooreDet_path n _ _ t (hasDerivAt_quaternionHessian_path OAI.Analysis.Calculus.Quaternion.fourSlots hf x v t)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreLinearization_directional_eq {n : ℕ} {f F : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) {x : CoordinateSpace n 4} (v : CoordinateSpace n 4)
    (hF : DifferentiableAt ℝ F x)
    (heq : (fun y ↦ OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f y)) =ᶠ[𝓝 x] F) :
    mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f) (directionalDerivative f v) x =
      directionalDerivative F v x := by
  have hc : Continuous (fun a : ℝ ↦ x + a • v) := by fun_prop
  have ht : Tendsto (fun a : ℝ ↦ x + a • v) (𝓝 0) (𝓝 x) := by
    simpa using hc.tendsto 0
  have hD := (hasDerivAt_mooreHessian_path hf x v 0).congr_of_eventuallyEq (heq.comp_tendsto ht).symm
  have hFx : DifferentiableAt ℝ F (x + (0 : ℝ) • v) := by simpa using hF
  have hl : HasDerivAt (fun a : ℝ ↦ x + a • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hFD := hFx.hasFDerivAt.comp_hasDerivAt 0 hl
  simpa only [zero_smul, add_zero, directionalDerivative] using hD.unique hFD

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreLinearization_directional_eq_on_open {n : ℕ} {f F : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) {Ω : Set (CoordinateSpace n 4)} (hΩ : IsOpen Ω)
    (hF : DifferentiableOn ℝ F Ω)
    (heq : ∀ x ∈ Ω, OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x) = F x)
    (v : CoordinateSpace n 4) {x : CoordinateSpace n 4} (hx : x ∈ Ω) :
    mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f) (directionalDerivative f v) x =
      directionalDerivative F v x := by
  apply mooreLinearization_directional_eq hf v ((hF x hx).differentiableAt (hΩ.mem_nhds hx))
  filter_upwards [hΩ.mem_nhds hx] with y hy
  exact heq y hy

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0374

noncomputable section WrapFile0334
noncomputable section

namespace OAI.OLinearAlgebra.Moore

open Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realTrace_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (A - B) = realTrace A - realTrace B := by simp [realTrace]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realTrace_mul_single {n : ℕ} (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (i j : Fin n) (q : Quaternion ℝ) :
    realTrace (C * Matrix.single i j q) = (C j i * q).re := by
  change (∑ k, ∑ l, C k l * Matrix.single i j q l k).re = (C j i * q).re
  simp [Matrix.single, ite_and, mul_ite]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eq_zero_of_realTrace_mul_eq_zero {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (h : ∀ D, realTrace (C * D) = 0) : C = 0 := by
  apply Matrix.ext
  intro i j
  have he := h (Matrix.single j i (star (C i j)))
  rw [realTrace_mul_single, Quaternion.self_mul_star] at he
  exact Quaternion.normSq_eq_zero.mp he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realTrace_symmetric_variation {n : ℕ}
    (A C E : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : A.IsHermitian) (hC : C.IsHermitian) :
    realTrace (C * (E * A + A * Eᴴ)) = 2 * realTrace (A * C * E) := by
  have hAe : Aᴴ = A := hA
  have hCe : Cᴴ = C := hC
  have hfirst : realTrace (C * E * A) = realTrace (A * C * E) := by
    rw [realTrace_mul_comm (C * E) A, Matrix.mul_assoc]
  have hsecond : realTrace (C * A * Eᴴ) = realTrace (A * C * E) := by
    calc
      realTrace (C * A * Eᴴ) = realTrace (E * A * C)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAe, hCe, Matrix.mul_assoc]
      _ = realTrace (E * A * C) := realTrace_conjTranspose _
      _ = realTrace (A * C * E) := by
        rw [Matrix.mul_assoc, realTrace_mul_comm E (A * C)]
  rw [Matrix.mul_add, realTrace_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hfirst, hsecond]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mul_mooreCofactor {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : A.IsHermitian) :
    A * mooreCofactor n A = mooreDet n A • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_realTrace_mul_eq_zero
  intro E
  have hAe : Aᴴ = A := hA
  have hvar : (E * A + A * Eᴴ).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hAe, add_comm]
  have h := mooreDifferential_congruence n A E
  rw [← mooreCofactor_pairing n A _ hvar,
    realTrace_symmetric_variation A _ E hA (mooreCofactor_isHermitian n A),
    complexify_trace_real] at h
  have ht : (∑ i, (E i i).re) = realTrace E := by
    change (∑ i, (E i i).re) = (∑ i, E i i).re
    rw [quaternion_re_sum]
  rw [ht] at h
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, realTrace_sub, realTrace_smul]
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreCofactor_mul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : A.IsHermitian) :
    mooreCofactor n A * A = mooreDet n A • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) := by
  have h := congrArg Matrix.conjTranspose (mul_mooreCofactor A hA)
  have hAe : Aᴴ = A := hA
  have hCe : (mooreCofactor n A)ᴴ = mooreCofactor n A := mooreCofactor_isHermitian n A
  simpa only [Matrix.conjTranspose_mul, hAe, hCe, quaternionMatrix_conjTranspose_real_smul,
    Matrix.conjTranspose_one] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreCofactor_image_in_kernel {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : A.IsHermitian)
    (hdet : mooreDet n A = 0) (z : Fin n → Quaternion ℝ) :
    A *ᵥ (mooreCofactor n A *ᵥ z) = 0 := by
  rw [Matrix.mulVec_mulVec, mul_mooreCofactor A hA, hdet, zero_smul, Matrix.zero_mulVec]

end OAI.OLinearAlgebra.Moore
end
end WrapFile0334

noncomputable section WrapFile0335
noncomputable section

namespace OAI.OLinearAlgebra.Moore

open Matrix OAI.Analysis.PDE.Dirichlet
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinateProjector_eq_single (n : ℕ) (k : Fin n) :
    coordinateProjector n k = Matrix.single k k (1 : Quaternion ℝ) := by
  apply Matrix.ext
  intro i j
  simp [coordinateProjector, Matrix.single, eq_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinateProjector_isHermitian (n : ℕ) (k : Fin n) :
    (coordinateProjector n k).IsHermitian := by
  apply Matrix.ext
  intro i j
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp [Matrix.conjTranspose_apply, coordinateProjector, hi, hj]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionForm_coordinateProjector (n : ℕ) (k : Fin n) (z : Fin n → Quaternion ℝ) :
    (OAI.Analysis.PDE.Dirichlet.quaternionForm (coordinateProjector n k) z).re = Quaternion.normSq (z k) := by
  simp [OAI.Analysis.PDE.Dirichlet.quaternionForm, coordinateProjector, ite_and, Quaternion.star_mul_self]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreCofactor_diag (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (k : Fin n) :
    (mooreCofactor n A k k).re =
      mooreDet n (A + coordinateProjector n k) - mooreDet n A := by
  have hd := (hasDerivAt_mooreDet_affine A (coordinateProjector n k) 0).unique
    (hasDerivAt_mooreDet_coordinate n A k 0)
  simp only [zero_smul, add_zero] at hd
  calc
    (mooreCofactor n A k k).re = realTrace (mooreCofactor n A * coordinateProjector n k) := by
      rw [coordinateProjector_eq_single, realTrace_mul_single, mul_one]
    _ = mooreDifferential n A (coordinateProjector n k) :=
      mooreCofactor_pairing n A _ (coordinateProjector_isHermitian n k)
    _ = _ := hd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_add_coordinate_posDef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (k : Fin n)
    (hA : (complexify A).PosSemidef)
    (hT : ∀ z ≠ 0, z k = 0 → 0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm A z).re) :
    (complexify (A + coordinateProjector n k)).PosDef := by
  have hAH := isHermitian_of_complexify hA.isHermitian
  apply (complexify_posDef_iff (hAH.add (coordinateProjector_isHermitian n k))).mpr
  intro z hz
  rw [OAI.Analysis.PDE.Dirichlet.quaternionForm_add, Quaternion.re_add, quaternionForm_coordinateProjector]
  by_cases hk : z k = 0
  · simpa [hk] using hT z hz hk
  · exact add_pos_of_nonneg_of_pos ((complexify_posSemidef_iff hAH).mp hA z)
      (lt_of_le_of_ne (show 0 ≤ Quaternion.normSq (z k) from Quaternion.normSq_nonneg)
        (Ne.symm (Quaternion.normSq_ne_zero.mpr hk)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreCofactor_diag_pos_of_tangential_pos {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (k : Fin n)
    (hA : (complexify A).PosSemidef) (hdet : mooreDet n A = 0)
    (hT : ∀ z ≠ 0, z k = 0 → 0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm A z).re) :
    0 < (mooreCofactor n A k k).re := by
  rw [mooreCofactor_diag, hdet, sub_zero]
  exact mooreDet_pos_of_complexify_posDef _ (complexify_add_coordinate_posDef A k hA hT)

end OAI.OLinearAlgebra.Moore
end
end WrapFile0335

noncomputable section WrapFile1479
noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_of_real_holder_bound (f : E → F) {α C : ℝ} (hα : 0 < α)
    (hb : ∀ x y, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto f (𝓝 x) (𝓝 (f x))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun y : E ↦ C * ‖y - x‖ ^ α) :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
      (fun _ ↦ Or.inr hα.le))
  have ht : Tendsto (fun y : E ↦ C * ‖y - x‖ ^ α) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero] using hc.tendsto x
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ hb y x) ht

end OAI.Analysis.PDE.Schauder
end
end WrapFile1479
