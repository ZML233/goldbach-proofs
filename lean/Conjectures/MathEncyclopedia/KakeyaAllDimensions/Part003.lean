import Mathlib
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section WrapFile0318
namespace OAI.OLinearAlgebra.Moore

open Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionMatrix (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionMatrix_add (p q : Quaternion ℝ) :
    quaternionMatrix (p + q) = quaternionMatrix p + quaternionMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionMatrix] <;> ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionMatrix_zero : quaternionMatrix 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionMatrix]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionMatrix_one : quaternionMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionMatrix]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionMatrix_mul (p q : Quaternion ℝ) :
    quaternionMatrix (p * q) = quaternionMatrix p * quaternionMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quaternionMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionMatrixHom : Quaternion ℝ →+* Matrix (Fin 2) (Fin 2) ℂ where
  toFun := quaternionMatrix
  map_zero' := quaternionMatrix_zero
  map_one' := quaternionMatrix_one
  map_add' := quaternionMatrix_add
  map_mul' := quaternionMatrix_mul

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionMatrix_star (q : Quaternion ℝ) :
    quaternionMatrix (star q) = (quaternionMatrix q)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionMatrix]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionMatrix_injective : Function.Injective quaternionMatrix := by
  intro p q h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  have hr := congrArg Complex.re h00
  have hi := congrArg Complex.im h00
  have hj := congrArg Complex.re h01
  have hk := congrArg Complex.im h01
  exact Quaternion.ext p q hr hi hj hk

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def complexify {m n : Type*} (A : Matrix m n (Quaternion ℝ)) :
    Matrix (m × Fin 2) (n × Fin 2) ℂ :=
  fun i j => quaternionMatrix (A i.1 j.1) i.2 j.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_add {m n : Type*} (A B : Matrix m n (Quaternion ℝ)) :
    complexify (A + B) = complexify A + complexify B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (quaternionMatrix_add (A i j) (B i j))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_star {m n : Type*} (A : Matrix m n (Quaternion ℝ)) :
    complexify Aᴴ = (complexify A)ᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (quaternionMatrix_star (A j i))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_injective {m n : Type*} :
    Function.Injective (complexify : Matrix m n (Quaternion ℝ) → _) := by
  intro A B h
  funext i j
  apply quaternionMatrix_injective
  ext a b
  exact congrArg (fun M : Matrix (m × Fin 2) (n × Fin 2) ℂ => M (i, a) (j, b)) h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n (Quaternion ℝ)) (B : Matrix n p (Quaternion ℝ)) :
    complexify (A * B) = complexify A * complexify B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change quaternionMatrixHom (∑ k, A i k * B k j) a b =
    ∑ k : n × Fin 2, quaternionMatrix (A i k.1) a k.2 * quaternionMatrix (B k.1 j) k.2 b
  simp only [map_sum, map_mul, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_isHermitian {n : Type*} {A : Matrix n n (Quaternion ℝ)}
    (hA : A.IsHermitian) : (complexify A).IsHermitian := by
  rw [Matrix.IsHermitian, ← complexify_star, hA]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def symplecticUnit : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def skewQuaternion (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  quaternionMatrix q * symplecticUnit

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem skewQuaternion_star (q : Quaternion ℝ) :
    skewQuaternion (star q) = -(skewQuaternion q)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [skewQuaternion, quaternionMatrix, symplecticUnit, Matrix.mul_apply,
      Fin.sum_univ_two]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def skewComplexify {n : Type*} (A : Matrix n n (Quaternion ℝ)) :
    Matrix (n × Fin 2) (n × Fin 2) ℂ :=
  fun i j => skewQuaternion (A i.1 j.1) i.2 j.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem skewComplexify_transpose {n : Type*} {A : Matrix n n (Quaternion ℝ)}
    (hA : A.IsHermitian) : (skewComplexify A)ᵀ = -skewComplexify A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have hij : A j i = star (A i j) := by
    simpa only [Matrix.conjTranspose_apply] using congrArg (fun M => M j i) hA.symm
  change skewQuaternion (A j i) b a = -(skewQuaternion (A i j) a b)
  rw [hij, skewQuaternion_star]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def pfaffian (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) : ℂ :=
  (2 ^ n * (n.factorial : ℂ))⁻¹ *
    ∑ σ : Equiv.Perm (Fin n × Fin 2),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (σ (i, 0)) (σ (i, 1))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def mooreDet (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : ℝ :=
  (pfaffian n (skewComplexify A)).re

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pfaffian_smul (n : ℕ) (c : ℂ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffian n (c • M) = c ^ n * pfaffian n M := by
  unfold pfaffian
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [mul_left_comm _ (c ^ n)]
  rw [← Finset.mul_sum]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pfaffian_zero (n : ℕ) : pfaffian (n + 1) 0 = 0 := by
  simp [pfaffian]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pfaffian_reindex (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (τ : Equiv.Perm (Fin n × Fin 2)) :
    pfaffian n (M.submatrix τ τ) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * pfaffian n M := by
  have hs : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
    have hz : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ) = 1 := by
      simp
    exact_mod_cast hz
  unfold pfaffian
  have he :
      (∑ σ : Equiv.Perm (Fin n × Fin 2),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (τ (σ (i, 0))) (τ (σ (i, 1)))) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∑ σ : Equiv.Perm (Fin n × Fin 2),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (σ (i, 0)) (σ (i, 1)) := by
    calc
      _ = ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∑ σ : Equiv.Perm (Fin n × Fin 2),
            ((Equiv.Perm.sign (τ * σ) : ℤ) : ℂ) *
              ∏ i : Fin n, M ((τ * σ) (i, 0)) ((τ * σ) (i, 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro σ _
        simp only [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, Equiv.Perm.mul_apply]
        symm
        calc
          _ = (((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
              (((Equiv.Perm.sign σ : ℤ) : ℂ) *
                ∏ i : Fin n, M (τ (σ (i, 0))) (τ (σ (i, 1)))) := by ring
          _ = _ := by rw [hs, one_mul]
      _ = _ := by
        congr 1
        exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ =>
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (σ (i, 0)) (σ (i, 1)))
  simp only [Matrix.submatrix_apply]
  rw [he]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pfaffian_diagonal_congruence (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (c : Fin n × Fin 2 → ℂ) :
    pfaffian n (of fun i j => c i * M i j * c j) =
      (∏ i, c i) * pfaffian n M := by
  have hp (σ : Equiv.Perm (Fin n × Fin 2)) :
      (∏ i : Fin n, c (σ (i, 0))) * (∏ i : Fin n, c (σ (i, 1))) = ∏ i, c i := by
    rw [← Finset.prod_mul_distrib]
    simpa only [Fintype.prod_prod_type, Fin.prod_univ_two] using Equiv.prod_comp σ c
  unfold pfaffian
  simp only [of_apply, Finset.prod_mul_distrib]
  have ht (σ : Equiv.Perm (Fin n × Fin 2)) :
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((∏ i : Fin n, c (σ (i, 0))) * (∏ i : Fin n, M (σ (i, 0)) (σ (i, 1))) *
            ∏ i : Fin n, c (σ (i, 1))) =
      (∏ i, c i) * (((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin n, M (σ (i, 0)) (σ (i, 1))) := by
    rw [← hp σ]
    ring
  simp_rw [ht]
  rw [← Finset.mul_sum]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pfaffian_one
    (M : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ) :
    pfaffian 1 M = (M (0, 0) (0, 1) - M (0, 1) (0, 0)) / 2 := by
  have hab : ((0, 0) : Fin 1 × Fin 2) ≠ (0, 1) := by decide
  have hp : (1 : Equiv.Perm (Fin 1 × Fin 2)) ≠ Equiv.swap (0, 0) (0, 1) := by
    intro h
    have hx := congrArg (fun e : Equiv.Perm (Fin 1 × Fin 2) => e (0, 0)) h
    simp at hx
  have hu : ({1, Equiv.swap ((0, 0) : Fin 1 × Fin 2) (0, 1)} :
      Finset (Equiv.Perm (Fin 1 × Fin 2))) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [hp, Fintype.card_perm]
  unfold pfaffian
  rw [← hu]
  simp [hp, Equiv.Perm.sign_swap hab]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_one (A : Matrix (Fin 1) (Fin 1) (Quaternion ℝ)) :
    mooreDet 1 A = (A 0 0).re := by
  rw [mooreDet, pfaffian_one]
  simp [skewComplexify, skewQuaternion, quaternionMatrix, symplecticUnit,
    Matrix.mul_apply, Fin.sum_univ_two]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem skewQuaternion_smul (c : ℝ) (q : Quaternion ℝ) :
    skewQuaternion (c • q) = (c : ℂ) • skewQuaternion q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [skewQuaternion, quaternionMatrix, symplecticUnit, Matrix.mul_apply,
      Fin.sum_univ_two]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_smul (n : ℕ) (c : ℝ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDet n (c • A) = c ^ n * mooreDet n A := by
  have h : skewComplexify (c • A) = (c : ℂ) • skewComplexify A := by
    ext ⟨i, a⟩ ⟨j, b⟩
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
      (skewQuaternion_smul c (A i j))
  unfold mooreDet
  rw [h, pfaffian_smul, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def pairingMultilinear {I : Type*} [Fintype I] (M : Matrix I I ℂ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 => I → ℂ) ℂ :=
  MultilinearMap.mk' (fun v => v 0 ⬝ᵥ (M *ᵥ v 1))
    (by
      intro v i x y
      fin_cases i <;>
        simp [Function.update, add_dotProduct, dotProduct_add, Matrix.mulVec_add])
    (by
      intro v i c x
      fin_cases i <;>
        simp [Function.update, smul_dotProduct, dotProduct_smul, Matrix.mulVec_smul])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def pairProduct (n : ℕ) (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin n × Fin 2 => (Fin n × Fin 2) → ℂ) ℂ :=
  (((MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compMultilinearMap
    (fun _ => pairingMultilinear M)).domDomCongr (Equiv.sigmaEquivProd (Fin n) (Fin 2)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pairProduct_apply (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (v : (Fin n × Fin 2) → (Fin n × Fin 2) → ℂ) :
    pairProduct n M v = ∏ i : Fin n, v (i, 0) ⬝ᵥ (M *ᵥ v (i, 1)) := by
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def pfaffianAlternating (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    AlternatingMap ℂ ((Fin n × Fin 2) → ℂ) ℂ (Fin n × Fin 2) :=
  (2 ^ n * (n.factorial : ℂ))⁻¹ • (pairProduct n M).alternatization

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pfaffianAlternating_apply (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (v : (Fin n × Fin 2) → (Fin n × Fin 2) → ℂ) :
    pfaffianAlternating n M v =
      pfaffian n (of fun i j => v i ⬝ᵥ (M *ᵥ v j)) := by
  simp only [pfaffianAlternating, AlternatingMap.smul_apply,
    MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
    pairProduct_apply, pfaffian, of_apply, smul_eq_mul,
    Units.smul_def, zsmul_eq_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pfaffianAlternating_basis (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffianAlternating n M (Pi.basisFun ℂ (Fin n × Fin 2)) = pfaffian n M := by
  rw [pfaffianAlternating_apply]
  congr 1
  ext i j
  simp [Pi.basisFun_apply, dotProduct, Matrix.mulVec, Pi.single_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pfaffian_congruence (n : ℕ)
    (M B : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffian n (B * M * Bᵀ) = B.det * pfaffian n M := by
  have hb : (of fun i j => B i ⬝ᵥ (M *ᵥ B j)) = B * M * Bᵀ := by
    ext i j
    simp only [of_apply, Matrix.mul_apply, transpose_apply, dotProduct, mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have ht := (pfaffianAlternating n M).eq_smul_basis_det
    (Pi.basisFun ℂ (Fin n × Fin 2))
  have he := congrArg (fun f : AlternatingMap ℂ ((Fin n × Fin 2) → ℂ) ℂ (Fin n × Fin 2) =>
    f (fun i j => B i j)) ht
  rw [AlternatingMap.smul_apply, pfaffianAlternating_basis, Pi.basisFun_det_apply,
    pfaffianAlternating_apply, hb] at he
  change pfaffian n (B * M * Bᵀ) = pfaffian n M * B.det at he
  exact he.trans (mul_comm _ _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def symplecticMatrix (n : ℕ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  of fun i j => if i.1 = j.1 then symplecticUnit i.2 j.2 else 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_mul_symplectic (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    complexify A * symplecticMatrix n = skewComplexify A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, complexify, symplecticMatrix,
    skewComplexify, skewQuaternion, mul_ite]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem symplectic_mul_transpose (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    symplecticMatrix n * (complexify A)ᵀ = complexify Aᴴ * symplecticMatrix n := by
  rw [complexify_mul_symplectic]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, symplecticMatrix, of_apply,
    Matrix.transpose_apply, complexify, skewComplexify, Matrix.conjTranspose_apply]
  simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change (symplecticUnit * (quaternionMatrix (A j i))ᵀ) a b =
    skewQuaternion (star (A j i)) a b
  rw [skewQuaternion_star, skewQuaternion, Matrix.transpose_mul]
  have hj : symplecticUnitᵀ = -symplecticUnit := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symplecticUnit]
  rw [hj, Matrix.neg_mul, neg_neg]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem skewComplexify_congruence (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    skewComplexify (B * A * Bᴴ) =
      complexify B * skewComplexify A * (complexify B)ᵀ := by
  rw [← complexify_mul_symplectic, complexify_mul, complexify_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← symplectic_mul_transpose]
  rw [← complexify_mul_symplectic n A]
  simp only [Matrix.mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionic_pfaffian_congruence (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    pfaffian n (skewComplexify (B * A * Bᴴ)) =
      (complexify B).det * pfaffian n (skewComplexify A) := by
  rw [skewComplexify_congruence, pfaffian_congruence]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem det_symplecticMatrix (n : ℕ) : (symplecticMatrix n).det = 1 := by
  have hk : symplecticMatrix n =
      Matrix.kronecker (1 : Matrix (Fin n) (Fin n) ℂ) symplecticUnit := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [symplecticMatrix, Matrix.one_apply, ite_mul]
  rw [hk]
  change (Matrix.kroneckerMap (fun x y : ℂ => x * y)
    (1 : Matrix (Fin n) (Fin n) ℂ) symplecticUnit).det = 1
  have hd := Matrix.det_kronecker (1 : Matrix (Fin n) (Fin n) ℂ) symplecticUnit
  have hj : symplecticUnit.det = 1 := by norm_num [symplecticUnit, Matrix.det_fin_two]
  simpa only [Matrix.det_one, hj, one_pow, mul_one] using hd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_det_real (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (complexify A).det.im = 0 := by
  have h := congrArg Matrix.det (symplectic_mul_transpose n A)
  rw [Matrix.det_mul, Matrix.det_mul, complexify_star, Matrix.det_conjTranspose,
    Matrix.det_transpose, det_symplecticMatrix, one_mul, mul_one] at h
  have hi := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_congruence (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDet n (B * A * Bᴴ) = (complexify B).det.re * mooreDet n A := by
  unfold mooreDet
  rw [quaternionic_pfaffian_congruence, Complex.mul_re, complexify_det_real,
    zero_mul, sub_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pfaffian_map_star (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffian n (M.map star) = star (pfaffian n M) := by
  change pfaffian n (M.map (starRingEnd ℂ)) = (starRingEnd ℂ) (pfaffian n M)
  simp only [pfaffian, map_mul, map_inv₀, map_pow, map_ofNat, map_natCast,
    map_sum, map_prod, map_intCast, Matrix.map_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem symplecticMatrix_mul_transpose (n : ℕ) :
    symplecticMatrix n * (symplecticMatrix n)ᵀ = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst j
    fin_cases a <;> fin_cases b <;>
      simp [symplecticMatrix, symplecticUnit, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  · fin_cases a <;> fin_cases b <;>
      simp [symplecticMatrix, symplecticUnit, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, hij]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem skewComplexify_map_star (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (skewComplexify A).map star = symplecticMatrix n * complexify A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.map_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    symplecticMatrix, of_apply, complexify]
  simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [skewComplexify, skewQuaternion, quaternionMatrix, symplecticUnit,
      Matrix.mul_apply, Fin.sum_univ_two]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionic_pfaffian_real (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (pfaffian n (skewComplexify A)).im = 0 := by
  have hm : (skewComplexify A).map star =
      symplecticMatrix n * skewComplexify A * (symplecticMatrix n)ᵀ := by
    rw [skewComplexify_map_star, ← complexify_mul_symplectic]
    simp only [Matrix.mul_assoc, symplecticMatrix_mul_transpose, Matrix.mul_one]
  have h := pfaffian_congruence n (skewComplexify A) (symplecticMatrix n)
  rw [← hm, pfaffian_map_star, det_symplecticMatrix, one_mul] at h
  have hi := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

end OAI.OLinearAlgebra.Moore
end WrapFile0318

noncomputable section WrapFile0322
namespace OAI.OLinearAlgebra.Moore

open Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def pairPermutation (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) : Equiv.Perm (Fin n × Fin 2) :=
  Equiv.prodCongrLeft (fun _ : Fin 2 => τ) * Equiv.prodCongrRight ρ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pairPermutation_apply (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) (i : Fin n) (a : Fin 2) :
    pairPermutation n τ ρ (i, a) = (τ i, ρ i a) := by
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pairPermutation_sign (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) :
    Equiv.Perm.sign (pairPermutation n τ ρ) = ∏ i, Equiv.Perm.sign (ρ i) := by
  rw [pairPermutation, Equiv.Perm.sign_mul, Equiv.Perm.sign_prodCongrLeft,
    Equiv.Perm.sign_prodCongrRight, Fin.prod_univ_two, Int.units_mul_self, one_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pairPermutation_injective (n : ℕ) : Function.Injective
    (fun p : Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin 2)) =>
      pairPermutation n p.1 p.2) := by
  intro ⟨τ, ρ⟩ ⟨τ', ρ'⟩ h
  have ht : τ = τ' := by
    apply Equiv.ext
    intro i
    exact congrArg (fun σ : Equiv.Perm (Fin n × Fin 2) => (σ (i, 0)).1) h
  have hr : ρ = ρ' := by
    funext i
    apply Equiv.ext
    intro a
    exact congrArg (fun σ : Equiv.Perm (Fin n × Fin 2) => (σ (i, a)).2) h
  exact Prod.ext ht hr

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def PreservesPairs (n : ℕ) (σ : Equiv.Perm (Fin n × Fin 2)) : Prop :=
  ∀ i : Fin n, (σ (i, 0)).1 = (σ (i, 1)).1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pairPermutation_preserves (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) : PreservesPairs n (pairPermutation n τ ρ) := by
  intro i
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_pairPermutation (n : ℕ) (σ : Equiv.Perm (Fin n × Fin 2))
    (hσ : PreservesPairs n σ) :
    ∃ (τ : Equiv.Perm (Fin n)) (ρ : Fin n → Equiv.Perm (Fin 2)),
      pairPermutation n τ ρ = σ := by
  have hf (i : Fin n) (a : Fin 2) : (σ (i, a)).1 = (σ (i, 0)).1 := by
    fin_cases a
    · rfl
    · exact (hσ i).symm
  have hinj (i : Fin n) : Function.Injective (fun a : Fin 2 => (σ (i, a)).2) := by
    intro a b hab
    have he : σ (i, a) = σ (i, b) := Prod.ext ((hf i a).trans (hf i b).symm) hab
    exact congrArg Prod.snd (σ.injective he)
  let ρ : Fin n → Equiv.Perm (Fin 2) := fun i =>
    Equiv.ofBijective (fun a : Fin 2 => (σ (i, a)).2) ((Finite.injective_iff_bijective).mp (hinj i))
  have hτ : Function.Injective (fun i : Fin n => (σ (i, 0)).1) := by
    intro i j hij
    obtain ⟨b, hb⟩ := (ρ j).surjective ((σ (i, 0)).2)
    have he : σ (i, 0) = σ (j, b) := Prod.ext (hij.trans (hf j b).symm) hb.symm
    exact congrArg Prod.fst (σ.injective he)
  let τ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (fun i : Fin n => (σ (i, 0)).1) ((Finite.injective_iff_bijective).mp hτ)
  refine ⟨τ, ρ, ?_⟩
  apply Equiv.ext
  rintro ⟨i, a⟩
  apply Prod.ext
  · exact (hf i a).symm
  · rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem symplecticUnit_perm (ρ : Equiv.Perm (Fin 2)) :
    symplecticUnit (ρ 0) (ρ 1) = ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
  have hs : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hu : ({1, Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2))) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [hs, Fintype.card_perm]
  have hm : ρ ∈ ({1, Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2))) := by
    rw [hu]
    exact Finset.mem_univ ρ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl <;>
    simp [symplecticUnit, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pairPermutation_summand (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) :
    ((Equiv.Perm.sign (pairPermutation n τ ρ) : ℤ) : ℂ) *
      (∏ i : Fin n, symplecticMatrix n
        (pairPermutation n τ ρ (i, 0)) (pairPermutation n τ ρ (i, 1))) = 1 := by
  simp only [pairPermutation_apply, symplecticMatrix, of_apply, ite_true,
    symplecticUnit_perm, pairPermutation_sign, Units.coe_prod, Int.cast_prod]
  rw [← Finset.prod_mul_distrib]
  have hunit (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
    have hz : (u : ℤ) * (u : ℤ) = 1 := by
      simp
    exact_mod_cast hz
  simp [hunit]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pfaffian_symplecticMatrix (n : ℕ) : pfaffian n (symplecticMatrix n) = 1 := by
  classical
  let term (σ : Equiv.Perm (Fin n × Fin 2)) : ℂ :=
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i : Fin n, symplecticMatrix n (σ (i, 0)) (σ (i, 1))
  have hz (σ : Equiv.Perm (Fin n × Fin 2)) (hσ : ¬ PreservesPairs n σ) : term σ = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp hσ
    unfold term
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    simp [symplecticMatrix, hi]
  have hsum : (∑ σ, term σ) =
      ∑ p : Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin 2)),
        term (pairPermutation n p.1 p.2) := by
    calc
      _ = ∑ σ ∈ Finset.univ.filter (PreservesPairs n), term σ := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro σ _ hσ
        apply hz
        simpa using hσ
      _ = _ := by
        symm
        refine Finset.sum_bij (fun p _ => pairPermutation n p.1 p.2) ?_ ?_ ?_ ?_
        · intro p _
          simp [pairPermutation_preserves]
        · intro p _ q _ hpq
          exact pairPermutation_injective n hpq
        · intro σ hσ
          have hp : PreservesPairs n σ := (Finset.mem_filter.mp hσ).2
          obtain ⟨τ, ρ, h⟩ := exists_pairPermutation n σ hp
          exact ⟨(τ, ρ), Finset.mem_univ _, h⟩
        · intro p _
          rfl
  unfold pfaffian
  change (2 ^ n * (n.factorial : ℂ))⁻¹ * (∑ σ, term σ) = 1
  rw [hsum]
  have hterm (p : Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin 2))) :
      term (pairPermutation n p.1 p.2) = 1 := pairPermutation_summand n p.1 p.2
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin]
  norm_num only [Nat.factorial_two, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_one (n : ℕ) :
    complexify (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst j
    simp [complexify, Matrix.one_apply, quaternionMatrix_one]
  · simp [complexify, hij, quaternionMatrix_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_identity (n : ℕ) :
    mooreDet n (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) = 1 := by
  unfold mooreDet
  rw [← complexify_mul_symplectic, complexify_one, Matrix.one_mul,
    pfaffian_symplecticMatrix]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pfaffian_scalar_blocks (n : ℕ) (d : Fin n → ℂ) :
    pfaffian n (of fun i j => if i.1 = j.1 then d i.1 * symplecticUnit i.2 j.2 else 0) =
      ∏ i, d i := by
  let c : Fin n × Fin 2 → ℂ := fun i => if i.2 = 0 then d i.1 else 1
  have hm : (of fun i j : Fin n × Fin 2 =>
      if i.1 = j.1 then d i.1 * symplecticUnit i.2 j.2 else 0) =
      (of fun i j => c i * symplecticMatrix n i j * c j) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst j
      fin_cases a <;> fin_cases b <;> simp [c, symplecticMatrix, symplecticUnit]
    · simp [symplecticMatrix, hij]
  rw [hm, pfaffian_diagonal_congruence, pfaffian_symplecticMatrix, mul_one]
  simp [c, Fintype.prod_prod_type]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_real_diagonal (n : ℕ) (d : Fin n → ℝ) :
    mooreDet n (Matrix.diagonal (fun i => (d i : Quaternion ℝ))) = ∏ i, d i := by
  have hm : skewComplexify (Matrix.diagonal (fun i => (d i : Quaternion ℝ))) =
      (of fun i j : Fin n × Fin 2 =>
        if i.1 = j.1 then (d i.1 : ℂ) * symplecticUnit i.2 j.2 else 0) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst j
      fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
        simp [skewComplexify, skewQuaternion, quaternionMatrix, symplecticUnit,
          Matrix.mul_apply, Fin.sum_univ_two]
    · simp [skewComplexify, skewQuaternion, hij, quaternionMatrix_zero]
  rw [mooreDet, hm]
  have he := congrArg Complex.re (pfaffian_scalar_blocks n (fun i => (d i : ℂ)))
  simpa only [← Complex.ofReal_prod, Complex.ofReal_re] using he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_gram (n : ℕ) (B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDet n (B * Bᴴ) = (complexify B).det.re := by
  simpa only [Matrix.mul_one, mooreDet_identity, mul_one] using
    mooreDet_congruence n (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) B

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_det_of_unitary (n : ℕ)
    (B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hB : B * Bᴴ = 1) :
    (complexify B).det = 1 := by
  apply Complex.ext
  · have h := mooreDet_gram n B
    rw [hB, mooreDet_identity] at h
    exact h.symm
  · exact complexify_det_real n B

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_unitary_congruence (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hB : B * Bᴴ = 1) :
    mooreDet n (B * A * Bᴴ) = mooreDet n A := by
  rw [mooreDet_congruence, complexify_det_of_unitary n B hB]
  simp

end OAI.OLinearAlgebra.Moore
end WrapFile0322

noncomputable section WrapFile0333
namespace OAI.OLinearAlgebra.Moore

open Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_zero_of_normalized_kernel (n : ℕ)
    (H : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hH : H.IsHermitian)
    (v : Fin n → Quaternion ℝ) (k : Fin n) (hvk : v k = 1)
    (hv : H *ᵥ v = 0) : mooreDet n H = 0 := by
  let e : Fin n → Quaternion ℝ := Pi.single k 1
  let R : Matrix (Fin n) (Fin n) (Quaternion ℝ) := 1 - vecMulVec v e
  have hHeq : Hᴴ = H := hH
  have hright : H * R = H := by
    dsimp only [R]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, hv]
    simp
  have hleft : Rᴴ * H = H := by
    simpa only [Matrix.conjTranspose_mul, hHeq] using congrArg Matrix.conjTranspose hright
  have hcong : Rᴴ * H * (Rᴴ)ᴴ = H := by
    rw [Matrix.conjTranspose_conjTranspose, hleft, hright]
  have hdet : (complexify R).det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero (k, 0)
    rintro ⟨j, b⟩
    have hrow : R k j = 0 := by
      simp [R, e, Matrix.one_apply, vecMulVec_apply, hvk, Pi.single_apply, eq_comm]
    change quaternionMatrix (R k j) 0 b = 0
    rw [hrow, quaternionMatrix_zero]
    rfl
  have h := mooreDet_congruence n H Rᴴ
  rw [hcong, complexify_star, Matrix.det_conjTranspose, hdet] at h
  simpa using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_zero_of_kernel (n : ℕ)
    (H : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hH : H.IsHermitian)
    (v : Fin n → Quaternion ℝ) (hv : H *ᵥ v = 0) (hne : v ≠ 0) :
    mooreDet n H = 0 := by
  have hex : ∃ k, v k ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    funext k
    exact h k
  obtain ⟨k, hk⟩ := hex
  let w : Fin n → Quaternion ℝ := fun j => v j * (v k)⁻¹
  have hwk : w k = 1 := mul_inv_cancel₀ hk
  have hw : H *ᵥ w = 0 := by
    funext j
    change (∑ i, H j i * (v i * (v k)⁻¹)) = 0
    simp only [← mul_assoc, ← Finset.sum_mul]
    change (H *ᵥ v) j * (v k)⁻¹ = 0
    rw [hv]
    simp
  exact mooreDet_zero_of_normalized_kernel n H hH w k hwk hw

end OAI.OLinearAlgebra.Moore
end WrapFile0333

noncomputable section WrapFile0319
namespace OAI.Analysis.PDE.Energy

open MeasureTheory Matrix
open scoped MatrixOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_segment (n : ℕ) (X Y : ℝ) :
    (∫ t in (0 : ℝ)..1, t ^ (n + 1) * X + t ^ n * (1 - t) * Y) =
      X / (n + 2) + Y / ((n + 1) * (n + 2)) := by
  have h : (fun t : ℝ => t ^ (n + 1) * X + t ^ n * (1 - t) * Y) =
      (fun t => t ^ (n + 1) * X + (t ^ n * Y - t ^ (n + 1) * Y)) := by
    funext t
    rw [pow_succ]
    ring
  rw [h, intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, integral_pow, integral_pow]
  · simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add,
      Nat.cast_one]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem segment_energy_comparison (n : ℕ) {X Y : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hYX : Y ≤ (n + 1) * X) :
    let E := -(∫ t in (0 : ℝ)..1, t ^ (n + 1) * X + t ^ n * (1 - t) * Y)
    (n : ℝ) / (n + 2) * X ≤ X + E ∧ X + E ≤ X := by
  dsimp only
  rw [integral_segment]
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hn2 : (0 : ℝ) < n + 2 := by positivity
  constructor
  · have hYdiv : Y / ((n + 1) * (n + 2)) ≤ X / (n + 2) := by
      apply (div_le_iff₀ (mul_pos hn1 hn2)).mpr
      calc
        Y ≤ (n + 1) * X := hYX
        _ = X / (n + 2) * ((n + 1) * (n + 2)) := by field_simp
    have hid : (n : ℝ) / (n + 2) * X = X - 2 * (X / (n + 2)) := by
      field_simp
      ring
    rw [hid]
    linarith
  · have : 0 ≤ X / (n + 2) + Y / ((n + 1) * (n + 2)) := by positivity
    linarith

section Matrices

variable {n : Type*} [Fintype n] [DecidableEq n]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem trace_mul_nonneg {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hA.mul_mul_conjTranspose_same C).trace_nonneg

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem schur_remainder_posSemidef
    (B : Matrix Unit n ℝ) {D : Matrix n n ℝ} (hD : D.PosDef) [Invertible D] :
    (fromBlocks (B * D⁻¹ * Bᴴ) B Bᴴ D).PosSemidef := by
  rw [Matrix.PosDef.fromBlocks₂₂ _ _ hD, sub_self]
  exact Matrix.PosSemidef.zero

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem schur_trace_lower_bound
    {A : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ} (hA : A.PosSemidef)
    (ℓ : ℝ) (B : Matrix Unit n ℝ) {D : Matrix n n ℝ}
    (hD : D.PosDef) [Invertible D] :
    A (Sum.inl ()) (Sum.inl ()) * (ℓ - (B * D⁻¹ * Bᴴ) () ()) ≤
      (A * fromBlocks (of fun _ _ : Unit => ℓ) B Bᴴ D).trace := by
  let s := ℓ - (B * D⁻¹ * Bᴴ) () ()
  let Q := fromBlocks (of fun _ _ : Unit => ℓ) B Bᴴ D
  let E : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ := single (Sum.inl ()) (Sum.inl ()) s
  have heq : Q - E = fromBlocks (B * D⁻¹ * Bᴴ) B Bᴴ D := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [Q, E, s, fromBlocks, single]
      | inr j => simp [Q, E, fromBlocks, single]
    | inr i =>
      cases j with
      | inl j => simp [Q, E, fromBlocks, single]
      | inr j => simp [Q, E, fromBlocks, single]
  have hp := trace_mul_nonneg hA (schur_remainder_posSemidef B hD)
  rw [← heq, Matrix.mul_sub, trace_sub] at hp
  have htr : (A * E).trace = A (Sum.inl ()) (Sum.inl ()) * s := by
    simp [E, trace_mul_single]
  rw [htr] at hp
  exact sub_nonneg.mp hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem det_time_block (ℓ : ℝ) (B : Matrix Unit n ℝ)
    (D : Matrix n n ℝ) [Invertible D] :
    (fromBlocks (of fun _ _ : Unit => ℓ) B Bᴴ D).det =
      D.det * (ℓ - (B * D⁻¹ * Bᴴ) () ()) := by
  rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv]
  congr 1
  rw [det_unique]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem schur_energy_inequality
    {A : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ} (hA : A.PosSemidef)
    (ℓ : ℝ) (B : Matrix Unit n ℝ) {D : Matrix n n ℝ}
    (hD : D.PosDef) [Invertible D] {lam : ℝ} (hlam : lam ≠ 0)
    (hdet : D.det = lam * A (Sum.inl ()) (Sum.inl ())) :
    (fromBlocks (of fun _ _ : Unit => ℓ) B Bᴴ D).det / lam ≤
      (A * fromBlocks (of fun _ _ : Unit => ℓ) B Bᴴ D).trace := by
  rw [det_time_block, hdet]
  convert schur_trace_lower_bound hA ℓ B hD using 1
  field_simp

end Matrices

section RankOne

variable {n : Type*} [Fintype n] [DecidableEq n]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem det_add_outer {D : Matrix n n ℝ} (hD : D.det ≠ 0)
    (u v : n → ℝ) :
    (D + vecMulVec u v).det = D.det * (1 + v ⬝ᵥ (D⁻¹ *ᵥ u)) := by
  have hm : vecMulVec u v = replicateCol Unit u * replicateRow Unit v := by
    ext i j
    simp [Matrix.mul_apply, vecMulVec]
  rw [hm, det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr hD)]
  congr 1
  rw [det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq]
  congr 1
  simp only [Matrix.mul_apply, replicateCol_apply, replicateRow_apply, dotProduct, mulVec,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  ext i
  congr 1
  ext j
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem det_rank_one_segment (k : ℕ)
    {D : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ} (hD : D.det ≠ 0)
    (u v : Fin (k + 2) → ℝ) (t : ℝ) :
    (t • D + (1 - t) • vecMulVec u v).det =
      t ^ (k + 2) * D.det +
        t ^ (k + 1) * (1 - t) * (D.det * (v ⬝ᵥ (D⁻¹ *ᵥ u))) := by
  by_cases ht : t = 0
  · subst t
    simp [det_vecMulVec]
  · have hscale : t • D + (1 - t) • vecMulVec u v =
        t • (D + vecMulVec (((1 - t) / t) • u) v) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
        Pi.smul_apply]
      field_simp
    rw [hscale, det_smul, det_add_outer hD, mulVec_smul, dotProduct_smul]
    simp only [Fintype.card_fin, smul_eq_mul]
    rw [pow_succ t (k + 1)]
    field_simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_det_rank_one_segment (k : ℕ)
    {D : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ} (hD : D.det ≠ 0)
    (u v : Fin (k + 2) → ℝ) :
    (∫ t in (0 : ℝ)..1, (t • D + (1 - t) • vecMulVec u v).det) =
      D.det / (k + 3) +
        (D.det * (v ⬝ᵥ (D⁻¹ *ᵥ u))) / ((k + 2) * (k + 3)) := by
  simp_rw [det_rank_one_segment k hD u v]
  convert integral_segment (k + 1) D.det (D.det * (v ⬝ᵥ (D⁻¹ *ᵥ u))) using 1
  push_cast
  ring

end RankOne

end OAI.Analysis.PDE.Energy
end WrapFile0319

noncomputable section WrapFile0320
namespace OAI.OLinearAlgebra.Moore

open Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem prod_affine_of_sparse {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] (f g : I → R)
    (hg : ∀ i j, i ≠ j → g i = 0 ∨ g j = 0) (t : R) :
    (∏ i, (f i + t * g i)) =
      (∏ i, f i) + t * ((∏ i, (f i + g i)) - ∏ i, f i) := by
  classical
  by_cases hz : ∀ i, g i = 0
  · simp [hz]
  · obtain ⟨k, hk⟩ := not_forall.mp hz
    have hzero (i : I) (hi : i ≠ k) : g i = 0 := (hg i k hi).resolve_right hk
    have hp (s : R) : (∏ i, (f i + s * g i)) =
        (f k + s * g k) * ∏ i ∈ Finset.univ.erase k, f i := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [hzero i (Finset.ne_of_mem_erase hi), mul_zero, add_zero]
    have hbase : (∏ i, f i) = f k * ∏ i ∈ Finset.univ.erase k, f i :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
    have hone := hp 1
    simp only [one_mul] at hone
    rw [hp, hone, hbase]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def pairedPerturbation (n : ℕ) (k : Fin n) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  fun i j => if i = (k, 0) ∧ j = (k, 1) then 1
    else if i = (k, 1) ∧ j = (k, 0) then -1 else 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pairedPerturbation_support (n : ℕ) (k : Fin n)
    (i j : Fin n × Fin 2) (h : pairedPerturbation n k i j ≠ 0) :
    i = (k, 0) ∨ j = (k, 0) := by
  by_contra hh
  simp only [not_or] at hh
  simp [pairedPerturbation, hh.1, hh.2] at h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pairedPerturbation_sparse (n : ℕ) (k : Fin n)
    (σ : Equiv.Perm (Fin n × Fin 2)) (i j : Fin n) (hij : i ≠ j) :
    pairedPerturbation n k (σ (i, 0)) (σ (i, 1)) = 0 ∨
      pairedPerturbation n k (σ (j, 0)) (σ (j, 1)) = 0 := by
  by_contra hh
  simp only [not_or] at hh
  have hi := pairedPerturbation_support n k _ _ hh.1
  have hj := pairedPerturbation_support n k _ _ hh.2
  rcases hi with hi | hi <;> rcases hj with hj | hj
  all_goals
    have he := σ.injective (hi.trans hj.symm)
    exact hij (congrArg Prod.fst he)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pfaffian_add_paired (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) (k : Fin n) (t : ℂ) :
    pfaffian n (M + t • pairedPerturbation n k) =
      pfaffian n M + t * (pfaffian n (M + pairedPerturbation n k) - pfaffian n M) := by
  unfold pfaffian
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [prod_affine_of_sparse _ _ (pairedPerturbation_sparse n k _)]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [mul_left_comm _ t]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def coordinateProjector (n : ℕ) (k : Fin n) : Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  fun i j => if i = k ∧ j = k then 1 else 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem skewComplexify_coordinateProjector (n : ℕ) (k : Fin n) :
    skewComplexify (coordinateProjector n k) = pairedPerturbation n k := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    fin_cases a <;> fin_cases b <;>
    simp [coordinateProjector, pairedPerturbation, skewComplexify, skewQuaternion,
      quaternionMatrix, symplecticUnit, Matrix.mul_apply, Fin.sum_univ_two, hi, hj] <;> rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem skewComplexify_add {I : Type*} (A B : Matrix I I (Quaternion ℝ)) :
    skewComplexify (A + B) = skewComplexify A + skewComplexify B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change ((quaternionMatrix (A i j + B i j)) * symplecticUnit) a b = _
  rw [quaternionMatrix_add, Matrix.add_mul]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem skewComplexify_real_smul {I : Type*} (A : Matrix I I (Quaternion ℝ)) (s : ℝ) :
    skewComplexify (s • A) = (s : ℂ) • skewComplexify A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (skewQuaternion_smul s (A i j))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_add_coordinate (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (k : Fin n) (t : ℝ) :
    mooreDet n (A + t • coordinateProjector n k) =
      mooreDet n A + t * (mooreDet n (A + coordinateProjector n k) - mooreDet n A) := by
  unfold mooreDet
  rw [skewComplexify_add, skewComplexify_real_smul, skewComplexify_coordinateProjector,
    pfaffian_add_paired]
  rw [skewComplexify_add, skewComplexify_coordinateProjector]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pfaffian_paired_zero (n : ℕ) (k : Fin (n + 2)) :
    pfaffian (n + 2) (pairedPerturbation (n + 2) k) = 0 := by
  have hp (σ : Equiv.Perm (Fin (n + 2) × Fin 2)) :
      (∏ i : Fin (n + 2), pairedPerturbation (n + 2) k (σ (i, 0)) (σ (i, 1))) = 0 := by
    rcases pairedPerturbation_sparse (n + 2) k σ 0 1 (by simp) with h | h
    · exact Finset.prod_eq_zero (Finset.mem_univ 0) h
    · exact Finset.prod_eq_zero (Finset.mem_univ 1) h
  simp [pfaffian, hp]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_coordinateProjector_zero (n : ℕ) (k : Fin (n + 2)) :
    mooreDet (n + 2) (coordinateProjector (n + 2) k) = 0 := by
  rw [mooreDet, skewComplexify_coordinateProjector, pfaffian_paired_zero]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_rankOne_pencil (n : ℕ)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) (Quaternion ℝ))
    (k : Fin (n + 2)) (t s : ℝ) :
    mooreDet (n + 2) (t • A + s • coordinateProjector (n + 2) k) =
      t ^ (n + 2) * mooreDet (n + 2) A +
      s * t ^ (n + 1) *
        (mooreDet (n + 2) (A + coordinateProjector (n + 2) k) - mooreDet (n + 2) A) := by
  by_cases ht : t = 0
  · simp [ht, mooreDet_smul, mooreDet_coordinateProjector_zero]
  · have hm : t • A + s • coordinateProjector (n + 2) k =
        t • (A + (s / t) • coordinateProjector (n + 2) k) := by
      rw [smul_add, smul_smul]
      congr 1
      rw [mul_div_cancel₀ s ht]
    rw [hm, mooreDet_smul, mooreDet_add_coordinate]
    have hpow : t ^ (n + 2) = t ^ (n + 1) * t := pow_succ t (n + 1)
    rw [hpow]
    field_simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_rankOne_segment (n : ℕ)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) (Quaternion ℝ))
    (k : Fin (n + 2)) (t : ℝ) :
    mooreDet (n + 2) (t • A + (1 - t) • coordinateProjector (n + 2) k) =
      t ^ (n + 2) * mooreDet (n + 2) A +
      (1 - t) * t ^ (n + 1) *
        (mooreDet (n + 2) (A + coordinateProjector (n + 2) k) - mooreDet (n + 2) A) :=
  mooreDet_rankOne_pencil n A k t (1 - t)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_mooreDet_coordinate (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (k : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mooreDet n (A + s • coordinateProjector n k))
      (mooreDet n (A + coordinateProjector n k) - mooreDet n A) t := by
  have hf : (fun s : ℝ => mooreDet n (A + s • coordinateProjector n k)) =
      fun s => mooreDet n A + s *
        (mooreDet n (A + coordinateProjector n k) - mooreDet n A) := by
    funext s
    exact mooreDet_add_coordinate n A k s
  rw [hf]
  convert! ((hasDerivAt_id t).mul_const
    (mooreDet n (A + coordinateProjector n k) - mooreDet n A)).const_add
      (mooreDet n A) using 1
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_mooreDet_rankOne_segment (n : ℕ)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) (Quaternion ℝ))
    (k : Fin (n + 2)) :
    (∫ t in (0 : ℝ)..1,
      mooreDet (n + 2) (t • A + (1 - t) • coordinateProjector (n + 2) k)) =
      mooreDet (n + 2) A / ((n : ℝ) + 3) +
      (mooreDet (n + 2) (A + coordinateProjector (n + 2) k) - mooreDet (n + 2) A) /
        (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  have hf : (fun t : ℝ =>
      mooreDet (n + 2) (t • A + (1 - t) • coordinateProjector (n + 2) k)) =
      fun t => t ^ ((n + 1) + 1) * mooreDet (n + 2) A +
        t ^ (n + 1) * (1 - t) *
          (mooreDet (n + 2) (A + coordinateProjector (n + 2) k) - mooreDet (n + 2) A) := by
    funext t
    rw [mooreDet_rankOne_segment]
    ring
  rw [hf, OAI.Analysis.PDE.Energy.integral_segment]
  norm_num [Nat.cast_add, Nat.cast_one]
  congr 2 <;> ring

end OAI.OLinearAlgebra.Moore
end WrapFile0320

noncomputable section WrapFile0321
namespace OAI.OLinearAlgebra.Moore

open Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def pfaffianDifferential (n : ℕ)
    (M N : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) : ℂ :=
  (2 ^ n * (n.factorial : ℂ))⁻¹ *
    ∑ σ : Equiv.Perm (Fin n × Fin 2), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, M (σ (j, 0)) (σ (j, 1))) *
        N (σ (i, 0)) (σ (i, 1))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_pfaffian_path (n : ℕ)
    (M : ℝ → Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (N : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (N i j) t) :
    HasDerivAt (fun s => pfaffian n (M s)) (pfaffianDifferential n (M t) N) t := by
  unfold pfaffian pfaffianDifferential
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  simpa only [smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ)
      (fun i _ => h (σ (i, 0)) (σ (i, 1))))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pfaffianDifferential_add (n : ℕ)
    (M N P : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffianDifferential n M (N + P) =
      pfaffianDifferential n M N + pfaffianDifferential n M P := by
  simp [pfaffianDifferential, mul_add, Finset.sum_add_distrib]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pfaffianDifferential_smul (n : ℕ) (c : ℂ)
    (M N : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffianDifferential n M (c • N) = c * pfaffianDifferential n M N := by
  have hg (a : ℂ) (f g : Fin n → ℂ) :
      a * (∑ i, f i * (c * g i)) = c * (a * ∑ i, f i * g i) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [pfaffianDifferential, Matrix.smul_apply, smul_eq_mul]
  rw [mul_left_comm c]
  congr 1
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  exact hg _ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pfaffianDifferential_self (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffianDifferential n M M = (n : ℂ) * pfaffian n M := by
  have hp (σ : Equiv.Perm (Fin n × Fin 2)) (i : Fin n) :
      (∏ j ∈ Finset.univ.erase i, M (σ (j, 0)) (σ (j, 1))) * M (σ (i, 0)) (σ (i, 1)) =
      ∏ j : Fin n, M (σ (j, 0)) (σ (j, 1)) :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  simp only [pfaffianDifferential, hp, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, pfaffian]
  simp_rw [mul_left_comm _ (n : ℂ), ← Finset.mul_sum]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def skewQuaternionEntryLinear (a b : Fin 2) : Quaternion ℝ →ₗ[ℝ] ℂ where
  toFun q := skewQuaternion q a b
  map_add' p q := by
    unfold skewQuaternion
    rw [quaternionMatrix_add, Matrix.add_mul]
    rfl
  map_smul' s q := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b) (skewQuaternion_smul s q)
    simpa only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def skewQuaternionEntryCLM (a b : Fin 2) : Quaternion ℝ →L[ℝ] ℂ :=
  (skewQuaternionEntryLinear a b).toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def mooreDifferential (n : ℕ)
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : ℝ :=
  (pfaffianDifferential n (skewComplexify A) (skewComplexify D)).re

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_mooreDet_path (n : ℕ)
    (A : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t) :
    HasDerivAt (fun s => mooreDet n (A s)) (mooreDifferential n (A t) D) t := by
  have hsk : ∀ i j : Fin n × Fin 2,
      HasDerivAt (fun s => skewComplexify (A s) i j) (skewComplexify D i j) t := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    exact (skewQuaternionEntryCLM a b).hasFDerivAt.comp_hasDerivAt t (h i j)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pfaffian_path n (fun s => skewComplexify (A s)) (skewComplexify D) t hsk)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_add (n : ℕ)
    (A D E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDifferential n A (D + E) = mooreDifferential n A D + mooreDifferential n A E := by
  simp only [mooreDifferential, skewComplexify_add, pfaffianDifferential_add, Complex.add_re]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_smul (n : ℕ) (c : ℝ)
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDifferential n A (c • D) = c * mooreDifferential n A D := by
  simp only [mooreDifferential, skewComplexify_real_smul, pfaffianDifferential_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_self (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDifferential n A A = (n : ℝ) * mooreDet n A := by
  rw [mooreDifferential, pfaffianDifferential_self, mooreDet]
  simp

end OAI.OLinearAlgebra.Moore
end WrapFile0321

noncomputable section WrapFile0323
namespace OAI.OLinearAlgebra.Moore

open Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def complexDetDifferential {I : Type*} [Fintype I] [DecidableEq I]
    (M N : Matrix I I ℂ) : ℂ :=
  ∑ σ : Equiv.Perm I, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∑ i : I, (∏ j ∈ Finset.univ.erase i, M (σ j) j) * N (σ i) i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_complexDet_path {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (N i j) t) :
    HasDerivAt (fun s => (M s).det) (complexDetDifferential (M t) N) t := by
  simp only [Matrix.det_apply', complexDetDifferential]
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  simpa only [smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => h (σ i) i))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexDetDifferential_one {I : Type*} [Fintype I] [DecidableEq I]
    (N : Matrix I I ℂ) : complexDetDifferential 1 N = N.trace := by
  classical
  have hex (σ : Equiv.Perm I) (hσ : σ ≠ 1) (i : I) :
      ∃ j, j ≠ i ∧ σ j ≠ j := by
    by_contra h
    push Not at h
    apply hσ
    apply Equiv.ext
    intro j
    by_cases hj : j = i
    · subst j
      by_cases hi : σ i = i
      · exact hi
      · exact σ.injective (h (σ i) hi)
    · exact h j hj
  unfold complexDetDifferential
  rw [Finset.sum_eq_single (1 : Equiv.Perm I)]
  · simp [Matrix.trace, Matrix.one_apply]
  · intro σ _ hσ
    apply mul_eq_zero.mpr
    right
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨j, hji, hj⟩ := hex σ hσ i
    have hp : (∏ l ∈ Finset.univ.erase i, (1 : Matrix I I ℂ) (σ l) l) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
      simp [hj]
    rw [hp, zero_mul]
  · simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_complexDet_identity {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ) (hM : M t = 1)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (N i j) t) :
    HasDerivAt (fun s => (M s).det) N.trace t := by
  have hd := hasDerivAt_complexDet_path M N t h
  rw [hM, complexDetDifferential_one] at hd
  exact hd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_quaternionMatrix_mul {I J K : Type*} [Fintype J]
    (A : ℝ → Matrix I J (Quaternion ℝ)) (B : ℝ → Matrix J K (Quaternion ℝ))
    (D : Matrix I J (Quaternion ℝ)) (E : Matrix J K (Quaternion ℝ)) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t)
    (hB : ∀ j k, HasDerivAt (fun s => B s j k) (E j k) t) :
    ∀ i k, HasDerivAt (fun s => (A s * B s) i k)
      ((D * B t + A t * E) i k) t := by
  intro i k
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hA i j).mul (hB j k))
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib, Pi.mul_apply] using! h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionStarLinear : Quaternion ℝ →ₗ[ℝ] Quaternion ℝ where
  toFun := star
  map_add' := star_add
  map_smul' s q := by
    ext <;> simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def quaternionStarCLM : Quaternion ℝ →L[ℝ] Quaternion ℝ :=
  quaternionStarLinear.toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_quaternionMatrix_star {I J : Type*}
    (A : ℝ → Matrix I J (Quaternion ℝ)) (D : Matrix I J (Quaternion ℝ)) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t) :
    ∀ j i, HasDerivAt (fun s => (A s)ᴴ j i) (Dᴴ j i) t := by
  intro j i
  exact quaternionStarCLM.hasFDerivAt.comp_hasDerivAt t (hA i j)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionMatrix_real_smul (s : ℝ) (q : Quaternion ℝ) :
    quaternionMatrix (s • q) = s • quaternionMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionMatrix]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_real_smul {I J : Type*} (s : ℝ) (A : Matrix I J (Quaternion ℝ)) :
    complexify (s • A) = s • complexify A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (quaternionMatrix_real_smul s (A i j))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_trace_real (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (complexify A).trace.re = 2 * ∑ i : Fin n, (A i i).re := by
  simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, complexify, quaternionMatrix,
    Finset.mul_sum, two_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_congruence (n : ℕ)
    (A E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDifferential n A (E * A + A * Eᴴ) =
      (complexify E).trace.re * mooreDet n A := by
  let B : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun s => 1 + s • E
  have hB0 : B 0 = 1 := by simp [B]
  have hB : ∀ i j, HasDerivAt (fun s => B s i j) (E i j) 0 := by
    intro i j
    change HasDerivAt (fun s : ℝ => (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j +
      s • E i j) (E i j) 0
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (E i j)).const_add
      ((1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j) using 1
    simp
  have hBA : ∀ i j, HasDerivAt (fun s => (B s * A) i j) ((E * A) i j) 0 := by
    have h := hasDerivAt_quaternionMatrix_mul B (fun _ => A) E 0 0 hB
      (fun i j => hasDerivAt_const 0 (A i j))
    simpa only [hB0, Matrix.mul_zero, add_zero] using h
  have hF : ∀ i j, HasDerivAt (fun s => (B s * A * (B s)ᴴ) i j)
      ((E * A + A * Eᴴ) i j) 0 := by
    have h := hasDerivAt_quaternionMatrix_mul (fun s => B s * A) (fun s => (B s)ᴴ)
      (E * A) Eᴴ 0 hBA (hasDerivAt_quaternionMatrix_star B E 0 hB)
    simpa only [hB0, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul] using h
  have hm := hasDerivAt_mooreDet_path n (fun s => B s * A * (B s)ᴴ) (E * A + A * Eᴴ) 0 hF
  simp only [hB0, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul] at hm
  have hCB (s : ℝ) : complexify (B s) = 1 + s • complexify E := by
    dsimp only [B]
    rw [complexify_add, complexify_one, complexify_real_smul]
  have hC : ∀ i j : Fin n × Fin 2,
      HasDerivAt (fun s => complexify (B s) i j) (complexify E i j) 0 := by
    intro i j
    simp only [hCB]
    change HasDerivAt (fun s : ℝ => (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) i j +
      s • complexify E i j) (complexify E i j) 0
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (complexify E i j)).const_add
      ((1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) i j) using 1
    simp
  have hd := hasDerivAt_complexDet_identity (fun s => complexify (B s)) (complexify E) 0
    (by rw [hB0, complexify_one]) hC
  have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd).mul_const (mooreDet n A)
  have hf : (fun s => mooreDet n (B s * A * (B s)ᴴ)) =
      fun s => (complexify (B s)).det.re * mooreDet n A := by
    funext s
    exact mooreDet_congruence n A (B s)
  rw [hf] at hm
  exact hm.unique hr

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionMatrix_conjTranspose_real_smul {I J : Type*}
    (s : ℝ) (A : Matrix I J (Quaternion ℝ)) : (s • A)ᴴ = s • Aᴴ := by
  apply Matrix.ext
  intro i j
  exact quaternionStarLinear.map_smul s (A j i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionRealTrace_mul_comm (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (∑ i, ((A * B) i i).re) = ∑ i, ((B * A) i i).re := by
  have h := congrArg Complex.re (Matrix.trace_mul_comm (complexify A) (complexify B))
  rw [← complexify_mul, ← complexify_mul, complexify_trace_real, complexify_trace_real] at h
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_inverse (n : ℕ)
    (A D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hAC : A * C = 1) (hCA : C * A = 1) :
    mooreDifferential n A D = mooreDet n A * ∑ i, ((C * D) i i).re := by
  have hAe : Aᴴ = A := hA
  have hDe : Dᴴ = D := hD
  have hCe : Cᴴ = C := by
    have hleft : Cᴴ * A = 1 := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hAe] using
        congrArg Matrix.conjTranspose hAC
    calc
      Cᴴ = Cᴴ * (A * C) := by rw [hAC, Matrix.mul_one]
      _ = (Cᴴ * A) * C := (Matrix.mul_assoc _ _ _).symm
      _ = C := by rw [hleft, Matrix.one_mul]
  let E : Matrix (Fin n) (Fin n) (Quaternion ℝ) := (1 / 2 : ℝ) • (D * C)
  have hEL : E * A = (1 / 2 : ℝ) • D := by
    dsimp only [E]
    rw [Matrix.smul_mul, Matrix.mul_assoc, hCA, Matrix.mul_one]
  have hER : A * Eᴴ = (1 / 2 : ℝ) • D := by
    dsimp only [E]
    rw [quaternionMatrix_conjTranspose_real_smul, Matrix.conjTranspose_mul, hCe, hDe,
      Matrix.mul_smul, ← Matrix.mul_assoc, hAC, Matrix.one_mul]
  have hE : E * A + A * Eᴴ = D := by
    rw [hEL, hER, ← add_smul]
    norm_num
  have htrace : (complexify E).trace.re = ∑ i, ((C * D) i i).re := by
    rw [complexify_trace_real]
    calc
      2 * ∑ i : Fin n, (E i i).re = 2 * ∑ i : Fin n, (1 / 2 : ℝ) * ((D * C) i i).re := rfl
      _ = ∑ i : Fin n, ((D * C) i i).re := by rw [← Finset.mul_sum]; ring
      _ = _ := quaternionRealTrace_mul_comm n D C
  have h := mooreDifferential_congruence n A E
  rw [hE, htrace] at h
  exact h.trans (mul_comm _ _)

end OAI.OLinearAlgebra.Moore
end WrapFile0323

noncomputable section WrapFile0324
namespace OAI.OLinearAlgebra.Moore

open Matrix
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isHermitian_of_complexify {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : (complexify A).IsHermitian) : A.IsHermitian := by
  apply complexify_injective
  rw [complexify_star]
  exact hA

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complex_trace_mul_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same C).trace_nonneg).1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_inverse_posDef (n : ℕ)
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hAC : A * C = 1) :
    (complexify C).PosDef := by
  have h : complexify A * complexify C = 1 := by
    rw [← complexify_mul, hAC, complexify_one]
  rw [← Matrix.inv_eq_right_inv h]
  exact hA.inv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_nonneg (n : ℕ)
    (A D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : (complexify D).PosSemidef)
    (hAC : A * C = 1) (hCA : C * A = 1) (hdet : 0 ≤ mooreDet n A) :
    0 ≤ mooreDifferential n A D := by
  rw [mooreDifferential_inverse n A D C (isHermitian_of_complexify hA.isHermitian)
    (isHermitian_of_complexify hD.isHermitian) hAC hCA]
  apply mul_nonneg hdet
  have hC := (complexify_inverse_posDef n A C hA hAC).posSemidef
  have h := complex_trace_mul_nonneg hC hD
  rw [← complexify_mul, complexify_trace_real] at h
  linarith

end OAI.OLinearAlgebra.Moore
end WrapFile0324

noncomputable section WrapFile0314
open Filter Set
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_deriv_nonpos_of_localMax {f : ℝ → ℝ} {a : ℝ}
    (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f a) :
    deriv (deriv f) a ≤ 0 := by
  have htaylor (x : ℝ) : taylorWithinEval f 2 univ a x =
      f a + (x - a) ^ 2 / 2 * deriv (deriv f) a := by
    simp [taylorWithinEval_succ, iteratedDerivWithin_univ, iteratedDeriv_succ,
      hmax.deriv_eq_zero]
    ring_nf
    simp
  have hlim := (taylor_isLittleO_univ (x₀ := a) hf).tendsto_div_nhds_zero
  have hlim' : Tendsto (fun x ↦ (f x - f a) / (x - a) ^ 2)
      (𝓝[≠] a) (𝓝 (deriv (deriv f) a / 2)) := by
    have hadd := (hlim.mono_left (show 𝓝[≠] a ≤ 𝓝 a from nhdsWithin_le_nhds)).add_const
      (deriv (deriv f) a / 2)
    simp only [zero_add] at hadd
    apply hadd.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : x - a ≠ 0 := sub_ne_zero.mpr hx
    rw [htaylor]
    field_simp
    ring
  have hle : ∀ᶠ x in 𝓝[≠] a, (f x - f a) / (x - a) ^ 2 ≤ 0 := by
    filter_upwards [hmax.filter_mono nhdsWithin_le_nhds] with x hx
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sq_nonneg _)
  have h := le_of_tendsto hlim' hle
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_nonpos_of_localMax
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) (v : E) :
    (fderiv ℝ (fderiv ℝ f) x v) v ≤ 0 := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • v)
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hg (t : ℝ) : HasDerivAt g (fderiv ℝ f (x + t • v) v) t :=
    ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t (hline t)
  have hgd : deriv g = fun t ↦ fderiv ℝ f (x + t • v) v :=
    funext fun t ↦ (hg t).deriv
  have hf' : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hsecond : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (x + t • v) v)
      ((fderiv ℝ (fderiv ℝ f) x v) v) 0 := by
    have hh := hf'.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 (hline 0)
    simpa [Function.comp_def] using HasDerivAt.clm_apply hh (hasDerivAt_const 0 v)
  have hgcont : ContDiff ℝ 2 g := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hlinecont : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
  have hlinet : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using hlinecont.tendsto 0
  have hmaxg : IsLocalMax g 0 := by
    change ∀ᶠ t in 𝓝 0, g t ≤ g 0
    simpa [g] using hlinet.eventually hmax
  have h := second_deriv_nonpos_of_localMax hgcont hmaxg
  rw [hgd, hsecond.deriv] at h
  exact h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def ellipticValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (a : E → ι → ℝ) (v : E → ι → E) (f : E → ℝ) (x : E) : ℝ :=
  ∑ i, a x i * ((fderiv ℝ (fderiv ℝ f) x (v x i)) (v x i))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ellipticValue_nonpos_of_localMax
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {f : E → ℝ} {x : E} (ha : ∀ i, 0 ≤ a x i)
    (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) :
    ellipticValue a v f x ≤ 0 := by
  exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (ha i)
    (hessian_nonpos_of_localMax hf hmax (v x i))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem strict_maximum_principle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {f : E → ℝ} {K : Set E} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (ha : ∀ x ∈ interior K, ∀ i, 0 ≤ a x i)
    (hL : ∀ x ∈ interior K, 0 < ellipticValue a v f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) :
    ∀ x ∈ K, f x ≤ M := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hf.continuous.continuousOn
  by_cases hyi : y ∈ interior K
  · have hlocal := hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hyi)
    have hnonpos := ellipticValue_nonpos_of_localMax (v := v) (ha y hyi) hf hlocal
    exact False.elim (not_lt_of_ge hnonpos (hL y hyi))
  · exact (hmax hx).trans (hbd y hy hyi)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ellipticValue_add_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (a : E → ι → ℝ) (v : E → ι → E)
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (c : ℝ) (x : E) :
    ellipticValue a v (fun y ↦ f y + c • g y) x =
      ellipticValue a v f x + c * ellipticValue a v g x := by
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
  unfold ellipticValue
  rw [hD, hD₂]
  simp only [add_apply, smul_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem maximum_principle_of_barrier
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {f b : E → ℝ} {K : Set E} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hb : ContDiff ℝ 2 b)
    (ha : ∀ x ∈ interior K, ∀ i, 0 ≤ a x i)
    (hL : ∀ x ∈ interior K, 0 ≤ ellipticValue a v f x)
    (hbL : ∀ x ∈ interior K, 0 < ellipticValue a v b x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) :
    ∀ x ∈ K, f x ≤ M := by
  intro x hx
  obtain ⟨z, hz, hbmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hb.continuous.continuousOn
  have hε (ε : ℝ) (hε : 0 < ε) : f x + ε * b x ≤ M + ε * b z := by
    refine strict_maximum_principle (v := v) hK (hf.add (hb.const_smul ε)) ha ?_ ?_ x hx
    · intro y hy
      rw [ellipticValue_add_smul a v hf hb]
      exact add_pos_of_nonneg_of_pos (hL y hy) (mul_pos hε (hbL y hy))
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
theorem hessian_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v : E) :
    (fderiv ℝ (fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2)) x v) v = 2 * ‖v‖ ^ 2 := by
  rw [fderiv_norm_sq, fderiv_const_smul (innerSL ℝ).differentiableAt]
  simp only [ContinuousLinearMap.fderiv, smul_apply]
  change (2 : ℕ) • (inner ℝ v v) = 2 * ‖v‖ ^ 2
  rw [real_inner_self_eq_norm_sq]
  simp [two_smul, two_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ellipticValue_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (a : E → ι → ℝ) (v : E → ι → E) (x : E) :
    ellipticValue a v (fun y : E ↦ ‖y‖ ^ 2) x = 2 * ∑ i, a x i * ‖v x i‖ ^ 2 := by
  simp only [ellipticValue, hessian_norm_sq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem maximum_principle
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {f : E → ℝ} {K : Set E} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (ha : ∀ x ∈ interior K, ∀ i, 0 ≤ a x i)
    (htrace : ∀ x ∈ interior K, 0 < ∑ i, a x i * ‖v x i‖ ^ 2)
    (hL : ∀ x ∈ interior K, 0 ≤ ellipticValue a v f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) :
    ∀ x ∈ K, f x ≤ M := by
  apply maximum_principle_of_barrier hK hf (contDiff_norm_sq ℝ) ha hL ?_ hbd
  intro x hx
  rw [ellipticValue_norm_sq]
  exact mul_pos (by norm_num) (htrace x hx)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dirichlet_comparison
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {f g : E → ℝ} {K : Set E}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (ha : ∀ x ∈ interior K, ∀ i, 0 ≤ a x i)
    (htrace : ∀ x ∈ interior K, 0 < ∑ i, a x i * ‖v x i‖ ^ 2)
    (hL : ∀ x ∈ interior K, ellipticValue a v g x ≤ ellipticValue a v f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ g x) :
    ∀ x ∈ K, f x ≤ g x := by
  have hd : ∀ x ∈ K, (fun y ↦ f y + (-1 : ℝ) • g y) x ≤ 0 := by
    apply maximum_principle hK (hf.add (hg.const_smul (-1 : ℝ))) ha htrace ?_ ?_
    · intro x hx
      rw [ellipticValue_add_smul a v hf hg]
      linarith [hL x hx]
    · intro x hx hxi
      simpa only [neg_smul, one_smul, ← sub_eq_add_neg, sub_nonpos] using hbd x hx hxi
  intro x hx
  simpa only [neg_smul, one_smul, ← sub_eq_add_neg, sub_nonpos] using hd x hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dirichlet_uniqueness
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {f g : E → ℝ} {K : Set E}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (ha : ∀ x ∈ interior K, ∀ i, 0 ≤ a x i)
    (htrace : ∀ x ∈ interior K, 0 < ∑ i, a x i * ‖v x i‖ ^ 2)
    (hL : ∀ x ∈ interior K, ellipticValue a v f x = ellipticValue a v g x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x = g x) :
    EqOn f g K := by
  have hfg := dirichlet_comparison hK hf hg ha htrace
    (fun x hx ↦ (hL x hx).ge) (fun x hx hxi ↦ (hbd x hx hxi).le)
  have hgf := dirichlet_comparison hK hg hf ha htrace
    (fun x hx ↦ (hL x hx).le) (fun x hx hxi ↦ (hbd x hx hxi).ge)
  exact fun x hx ↦ le_antisymm (hfg x hx) (hgf x hx)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0314

noncomputable section WrapFile0590
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_support_point_of_small_tilt {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContinuousOn f K) {x₀ : E} (hx₀ : x₀ ∈ K)
    (_hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (_hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R)
    (l : E →L[ℝ] ℝ) (hl : ‖l‖ * R < -f x₀) :
    ∃ y ∈ interior K, ∀ z ∈ K, f y + l (z - y) ≤ f z := by
  let g : E → ℝ := fun x ↦ f x - l (x - x₀)
  have hg : ContinuousOn g K := hf.sub (l.continuous.comp (continuous_id.sub continuous_const)).continuousOn
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn ⟨x₀, hx₀⟩ hg
  have hyi : y ∈ interior K := by
    by_contra hyn
    have hb := hboundary y hy hyn
    have hmy : f y - l (y - x₀) ≤ f x₀ := by
      have h : g y ≤ g x₀ := hmin hx₀
      simpa only [g, sub_self, map_zero, sub_zero] using h
    have hly : l (y - x₀) ≤ ‖l‖ * R :=
      (le_abs_self _).trans ((l.le_opNorm (y - x₀)).trans
        (mul_le_mul_of_nonneg_left (hradius y hy) (norm_nonneg l)))
    linarith
  refine ⟨y, hyi, ?_⟩
  intro z hz
  have h : f y - l (y - x₀) ≤ f z - l (z - x₀) := hmin hz
  simp only [map_sub] at h ⊢
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_eq_of_support {K : Set E} {f : E → ℝ} {y : E}
    (hy : y ∈ interior K) (hf : DifferentiableAt ℝ f y) (l : E →L[ℝ] ℝ)
    (hsupport : ∀ z ∈ K, f y + l (z - y) ≤ f z) : fderiv ℝ f y = l := by
  have hmin : IsLocalMin (fun z ↦ f z - l z) y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hy] with z hz
    have h := hsupport z hz
    rw [map_sub] at h
    linarith
  have hd := hf.hasFDerivAt.sub l.hasFDerivAt
  have hz : fderiv ℝ f y - l = 0 := hd.fderiv.symm.trans hmin.fderiv_eq_zero
  exact sub_eq_zero.mp hz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def lowerContactSet (K : Set E) (f : E → ℝ) : Set E :=
  {y | y ∈ interior K ∧ ∀ z ∈ K, f y + fderiv ℝ f y (z - y) ≤ f z}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_nonneg_of_mem_lowerContactSet {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {y : E} (hy : y ∈ lowerContactSet K f) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) y v v := by
  let l := fderiv ℝ f y
  have hmax : IsLocalMax (fun z ↦ l z - f z) y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hy.1] with z hz
    have h := hy.2 z hz
    change f y + l (z - y) ≤ f z at h
    rw [map_sub] at h
    linarith
  have hf₁ := hf.differentiable (by norm_num)
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD : fderiv ℝ (fun z ↦ l z - f z) = fun z ↦ l - fderiv ℝ f z := by
    funext z
    exact (l.hasFDerivAt.sub (hf₁ z).hasFDerivAt).fderiv
  have hD₂ : fderiv ℝ (fun z ↦ l - fderiv ℝ f z) y = -fderiv ℝ (fderiv ℝ f) y := by
    have hd : HasFDerivAt (fun z ↦ l - fderiv ℝ f z)
        (0 - fderiv ℝ (fderiv ℝ f) y) y :=
      (hasFDerivAt_const l y).sub (hf₂ y).hasFDerivAt
    simpa only [zero_sub] using hd.fderiv
  have h := OAI.Analysis.PDE.Dirichlet.hessian_nonpos_of_localMax (l.contDiff.sub hf) hmax v
  rw [hD, hD₂] at h
  simpa using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isClosed_supporting_tangent_set {K : Set E} {f : E → ℝ}
    (hf : Continuous f) (hDf : Continuous (fderiv ℝ f)) :
    IsClosed {y | ∀ z ∈ K, f y + fderiv ℝ f y (z - y) ≤ f z} := by
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro z
  apply isClosed_iInter
  intro _
  exact isClosed_le (hf.add (hDf.clm_apply (continuous_const.sub continuous_id))) continuous_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ball_subset_fderiv_image_lowerContactSet {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : Differentiable ℝ f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R) :
    Metric.ball (0 : E →L[ℝ] ℝ) (-f x₀ / R) ⊆ fderiv ℝ f '' lowerContactSet K f := by
  intro l hl
  have hl' : ‖l‖ * R < -f x₀ := (lt_div_iff₀ hR).mp (by simpa using hl)
  obtain ⟨y, hy, hsupport⟩ := exists_support_point_of_small_tilt hK hf.continuous.continuousOn
    hx₀ hnegative hboundary hR hradius l hl'
  have heq := fderiv_eq_of_support hy (hf y) l hsupport
  exact ⟨y, ⟨hy, by simpa only [heq] using hsupport⟩, heq⟩

end OAI.Analysis.PDE.Elliptic
end
end WrapFile0590

noncomputable section WrapFile0591
open Set MeasureTheory MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurableSet_lowerContactSet {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) : MeasurableSet (lowerContactSet K f) := by
  have hDf : Continuous (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous
  exact isOpen_interior.measurableSet.inter
    (isClosed_supporting_tangent_set hf.continuous hDf).measurableSet

omit [MeasurableSpace E] [BorelSpace E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ball_subset_gradient_image_lowerContactSet {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : Differentiable ℝ f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R) :
    Metric.ball (0 : E) (-f x₀ / R) ⊆ gradient f '' lowerContactSet K f := by
  intro v hv
  have hl : InnerProductSpace.toDual ℝ E v ∈ Metric.ball 0 (-f x₀ / R) := by
    simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hv
  obtain ⟨y, hy, heq⟩ := ball_subset_fderiv_image_lowerContactSet hK hf hx₀ hnegative
    hboundary hR hradius hl
  refine ⟨y, hy, ?_⟩
  simp only [gradient, heq, LinearIsometryEquiv.symm_apply_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contact_ball_measure_le_hessian_determinant
    (μ : Measure E) [IsAddHaarMeasure μ] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R) :
    μ (Metric.ball (0 : E) (-f x₀ / R)) ≤
      ∫⁻ x in lowerContactSet K f, ENNReal.ofReal |(fderiv ℝ (gradient f) x).det| ∂μ := by
  have hgrad : Differentiable ℝ (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.differentiable.comp
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
  calc
    μ (Metric.ball (0 : E) (-f x₀ / R)) ≤ μ (gradient f '' lowerContactSet K f) :=
      measure_mono (ball_subset_gradient_image_lowerContactSet hK
        (hf.differentiable (by norm_num)) hx₀ hnegative hboundary hR hradius)
    _ ≤ _ := addHaar_image_le_lintegral_abs_det_fderiv μ (measurableSet_lowerContactSet hf)
      (fun x _ ↦ (hgrad x).hasFDerivAt.hasFDerivWithinAt)

end OAI.Analysis.PDE.Elliptic
end
end WrapFile0591

noncomputable section WrapFile0518
open Set Filter
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localMax_of_compact_representatives {r f : E → ℝ} {K : Set E} (p : E → E)
    (hr : Continuous r) (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    {y : E} (hy : r y < 0) (hmax : IsMaxOn f K y) : IsLocalMax f y := by
  have hnear : ∀ᶠ z in 𝓝 y, r z < 0 := (isOpen_lt hr continuous_const).mem_nhds hy
  filter_upwards [hnear] with z hz
  rw [← hfp z hz.le]
  exact hmax (hrep z hz.le)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem strict_maximum_principle_representatives
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {r f : E → ℝ} {K : Set E} {M : ℝ} (p : E → E)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0}) (hr : Continuous r)
    (hf : ContDiff ℝ 2 f) (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    (ha : ∀ x, r x < 0 → ∀ i, 0 ≤ a x i)
    (hL : ∀ x, r x < 0 → 0 < ellipticValue a v f x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨p x, hrep x hx⟩ hf.continuous.continuousOn
  by_cases hyz : r y = 0
  · rw [← hfp x hx]
    exact (hmax (hrep x hx)).trans (hbd y hyz)
  · have hyneg : r y < 0 := lt_of_le_of_ne (hKD hy) hyz
    have hlocal := localMax_of_compact_representatives p hr hrep hfp hyneg hmax
    have hnonpos := ellipticValue_nonpos_of_localMax (v := v) (ha y hyneg) hf hlocal
    exact False.elim (not_lt_of_ge hnonpos (hL y hyneg))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem maximum_principle_representatives
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {r f : E → ℝ} {K : Set E} {M : ℝ} (p : E → E)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0})
    (hr : ContDiff ℝ 2 r) (hf : ContDiff ℝ 2 f)
    (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hrp : ∀ x, r x ≤ 0 → r (p x) = r x)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    (ha : ∀ x, r x < 0 → ∀ i, 0 ≤ a x i)
    (hL : ∀ x, r x < 0 → 0 ≤ ellipticValue a v f x)
    (hrL : ∀ x, r x < 0 → 0 < ellipticValue a v r x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  intro x hx
  have heps (ε : ℝ) (hε : 0 < ε) : f x + ε * r x ≤ M := by
    apply strict_maximum_principle_representatives (a := a) (v := v) p hK hKD hr.continuous
      (hf.add (hr.const_smul ε)) hrep _ ha _ _ x hx
    · intro z hz
      simp only [hfp z hz, hrp z hz]
    · intro z hz
      rw [ellipticValue_add_smul a v hf hr]
      exact add_pos_of_nonneg_of_pos (hL z hz) (mul_pos hε (hrL z hz))
    · intro z hz
      simpa only [hz, smul_zero, add_zero] using hbd z hz
  have ht : Tendsto (fun ε : ℝ ↦ f x + ε * r x) (𝓝[>] 0) (𝓝 (f x)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x + ε * r x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto ht (Filter.Eventually.mono self_mem_nhdsWithin (fun ε hε ↦ heps ε hε))

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0518

noncomputable section WrapFile0519
open Set Module
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def latticeRepresentative (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (x : E) : E :=
  e.symm (ZSpan.fract b (e x).1, (e x).2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def LatticePeriodic {W : Type*} (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (f : E → W) : Prop :=
  ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    f (e.symm ((e x).1 + (l : P), (e x).2)) = f x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem LatticePeriodic.representative {W : Type*} {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {f : E → W} (hf : LatticePeriodic e b f) (x : E) :
    f (latticeRepresentative e b x) = f x := by
  simpa only [latticeRepresentative, ZSpan.fract_apply, Submodule.coe_neg, sub_eq_add_neg]
    using hf x (-ZSpan.floor b (e x).1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def latticeSublevelCell (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (C : Set V)
    (r : E → ℝ) : Set E :=
  e.symm '' ((parallelepiped b) ×ˢ C) ∩ {x | r x ≤ 0}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_latticeSublevelCell (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r) :
    IsCompact (latticeSublevelCell e b C r) := by
  apply IsCompact.inter_right _ (isClosed_le hr continuous_const)
  exact (b.parallelepiped.isCompact.prod hC).image e.symm.continuous

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeRepresentative_mem_sublevelCell (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} {r : E → ℝ} (hr : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C) {x : E} (hx : r x ≤ 0) :
    latticeRepresentative e b x ∈ latticeSublevelCell e b C r := by
  constructor
  · refine ⟨(ZSpan.fract b (e x).1, (e x).2), ⟨?_, hbounded x hx⟩, rfl⟩
    exact ZSpan.fundamentalDomain_subset_parallelepiped b
      (ZSpan.fract_mem_fundamentalDomain b (e x).1)
  · change r (latticeRepresentative e b x) ≤ 0
    rw [hr.representative]
    exact hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem maximum_principle_lattice
    {κ : Type*} [Fintype κ] {a : E → κ → ℝ} {v : E → κ → E}
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r f : E → ℝ} {M : ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiff ℝ 2 f)
    (hrper : LatticePeriodic e b r) (hfper : LatticePeriodic e b f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (ha : ∀ x, r x < 0 → ∀ i, 0 ≤ a x i)
    (hL : ∀ x, r x < 0 → 0 ≤ ellipticValue a v f x)
    (hrL : ∀ x, r x < 0 → 0 < ellipticValue a v r x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  apply maximum_principle_representatives (a := a) (v := v) (latticeRepresentative e b)
    (isCompact_latticeSublevelCell e b hC hr.continuous) inter_subset_right hr hf
  · exact fun x hx ↦ latticeRepresentative_mem_sublevelCell e b hrper hbounded hx
  · exact fun x _ ↦ hrper.representative x
  · exact fun x _ ↦ hfper.representative x
  · exact ha
  · exact hL
  · exact hrL
  · exact hbd

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0519

noncomputable section WrapFile0328
namespace OAI.OLinearAlgebra.Moore

open Set

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem positive_of_scalar_linear_ode {f c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 1))
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (c t * f t) t)
    (h0 : 0 < f 0) : 0 < f 1 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hfc : ContinuousOn f (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0 := by
    intro t ht hz
    let g : ℝ → ℝ := fun s ↦ f (t - s)
    have hmem : ∀ s ∈ Icc 0 t, t - s ∈ Icc (0 : ℝ) 1 := by
      intro s hs
      constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
    have hg : ContinuousOn g (Icc 0 t) :=
      hfc.comp (continuous_const.sub continuous_id).continuousOn hmem
    have hg' : ∀ s ∈ Ico 0 t,
        HasDerivWithinAt g (-(c (t - s) * f (t - s))) (Ici s) s := by
      intro s hs
      have hd := (hf (t - s) (hmem s ⟨hs.1, hs.2.le⟩)).comp s
        ((hasDerivAt_const s t).sub (hasDerivAt_id s))
      convert! hd.hasDerivWithinAt using 1
      simp
    have hb : ∀ s ∈ Ico 0 t, ‖-(c (t - s) * f (t - s))‖ ≤ C * ‖g s‖ := by
      intro s hs
      simpa only [norm_neg, norm_mul, g] using
        mul_le_mul_of_nonneg_right (hC (t - s) (hmem s ⟨hs.1, hs.2.le⟩))
          (norm_nonneg (f (t - s)))
    have hzall := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hg hg'
      (show g 0 = 0 by simpa [g] using hz) hb
    have hz0 := hzall t ⟨ht.1, le_rfl⟩
    simp only [g, sub_self] at hz0
    linarith
  by_contra hn
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hfc
    (show 0 ∈ Icc (f 1) (f 0) from ⟨le_of_not_gt hn, h0.le⟩)
  exact hne t ht hft

end OAI.OLinearAlgebra.Moore
end WrapFile0328

noncomputable section WrapFile0592
open Matrix
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem abs_det_le_trace_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    |A.det| ≤ A.trace ^ Fintype.card ι := by
  rw [abs_of_nonneg hA.det_nonneg, hA.isHermitian.det_eq_prod_eigenvalues,
    hA.isHermitian.trace_eq_sum_eigenvalues]
  calc
    ∏ i, hA.isHermitian.eigenvalues i ≤
        ∏ _i : ι, ∑ j, hA.isHermitian.eigenvalues j := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact hA.eigenvalues_nonneg i
      · intro i _
        exact Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i)
    _ = _ := by simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem abs_det_le_trace_pow_operator (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsPositive) :
    |A.det| ≤ (LinearMap.trace ℝ E A.toLinearMap) ^ Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have hM := (LinearMap.posSemidef_toMatrix_iff b).mpr hA
  have h := abs_det_le_trace_pow hM
  simpa only [LinearMap.det_toMatrix, ← LinearMap.trace_eq_matrix_trace,
    Fintype.card_fin] using h

end OAI.Analysis.PDE.Elliptic
end
end WrapFile0592

noncomputable section WrapFile0593
open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inner_fderiv_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v w : E) :
    inner ℝ (fderiv ℝ (gradient f) x v) w = fderiv ℝ (fderiv ℝ f) x v w := by
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hd : fderiv ℝ (gradient f) x =
      (toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) := by
    exact ((toDual ℝ E).symm.hasFDerivAt.comp x (hf₂ x).hasFDerivAt).fderiv
  rw [hd]
  change ((toDual ℝ E) ((toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x v))) w = _
  rw [LinearIsometryEquiv.apply_symm_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_gradient_isSymmetric {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    (fderiv ℝ (gradient f) x).toLinearMap.IsSymmetric := by
  intro v w
  change inner ℝ (fderiv ℝ (gradient f) x v) w = inner ℝ v (fderiv ℝ (gradient f) x w)
  rw [real_inner_comm (fderiv ℝ (gradient f) x w) v,
    inner_fderiv_gradient hf, inner_fderiv_gradient hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_gradient_isPositive_of_contact {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {x : E} (hx : x ∈ lowerContactSet K f) :
    (fderiv ℝ (gradient f) x).toLinearMap.IsPositive := by
  refine ⟨fderiv_gradient_isSymmetric hf x, ?_⟩
  intro v
  change 0 ≤ inner ℝ (fderiv ℝ (gradient f) x v) v
  rw [inner_fderiv_gradient hf]
  exact hessian_nonneg_of_mem_lowerContactSet hf hx v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem trace_fderiv_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ (gradient f) x).toLinearMap = Laplacian.laplacian f x := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm]
  change inner ℝ (fderiv ℝ (gradient f) x (b i)) (b i) = _
  rw [inner_fderiv_gradient hf]
  simp [iteratedFDeriv_two_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem abs_det_fderiv_gradient_le_laplacian_pow {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {x : E} (hx : x ∈ lowerContactSet K f) :
    |(fderiv ℝ (gradient f) x).det| ≤ Laplacian.laplacian f x ^ Module.finrank ℝ E := by
  have h := abs_det_le_trace_pow_operator _ (fderiv_gradient_isPositive_of_contact hf hx)
  rwa [trace_fderiv_gradient hf] at h

end OAI.Analysis.PDE.Elliptic
end
end WrapFile0593

noncomputable section WrapFile1368
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem toDual_fderiv_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) :
    toDual ℝ E (fderiv ℝ (gradient f) x v) = fderiv ℝ (fderiv ℝ f) x v := by
  ext w
  exact inner_fderiv_gradient hf x v w

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_fderiv_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    ‖fderiv ℝ (gradient f) x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  apply ContinuousLinearMap.opNorm_ext
  intro v
  rw [← toDual_fderiv_gradient hf x v]
  exact ((toDual ℝ E).norm_map _).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_fderiv_gradient_sub {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x y : E) :
    ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ =
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ := by
  apply ContinuousLinearMap.opNorm_ext
  intro v
  simp only [sub_apply]
  rw [← toDual_fderiv_gradient hf x v, ← toDual_fderiv_gradient hf y v, ← map_sub]
  exact ((toDual ℝ E).norm_map _).symm

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1368
