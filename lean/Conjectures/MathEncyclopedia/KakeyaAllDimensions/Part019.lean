import Mathlib.Analysis.Matrix.Normed
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part010
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part013

noncomputable section WrapFile0336
noncomputable section

namespace OAI.OLinearAlgebra.Moore

open Matrix OAI.Analysis.Calculus.Quaternion

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_right_inverse_of_mulVec_injective {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hi : Function.Injective A.mulVec) :
    ∃ C : Matrix (Fin n) (Fin n) (Quaternion ℝ), A * C = 1 := by
  have hs : Function.Surjective (quaternionMulVecLinear A) :=
    LinearMap.surjective_of_injective hi
  choose v hv using hs
  let C : Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun i j ↦ v (Pi.single j 1) i
  refine ⟨C, ?_⟩
  apply Matrix.ext
  intro i j
  have h := congrFun (hv (Pi.single j 1)) i
  change (A *ᵥ v (Pi.single j 1)) i = (Pi.single j (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i at h
  change (A *ᵥ v (Pi.single j 1)) i = (1 : Matrix _ _ _) i j
  simpa only [Matrix.one_apply, Pi.single_apply, eq_comm] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def columnExtension {n : ℕ} (v : Fin n → Quaternion ℝ) (k : Fin n) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  1 + vecMulVec (v - Pi.single k 1) (Pi.single k 1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem columnExtension_mulVec {n : ℕ} (v x : Fin n → Quaternion ℝ) (k : Fin n) :
    columnExtension v k *ᵥ x = fun i ↦ x i +
      (v i - (Pi.single k (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i) * x k := by
  funext i
  rw [columnExtension, Matrix.add_mulVec, Matrix.one_mulVec]
  change x i + (∑ j, ((v i - (Pi.single k (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i) *
    (Pi.single k (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) j) * x j) = _
  simp [Pi.single_apply, mul_ite, ite_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem columnExtension_mulVec_injective {n : ℕ} (v : Fin n → Quaternion ℝ)
    (k : Fin n) (hk : v k ≠ 0) : Function.Injective (columnExtension v k).mulVec := by
  change Function.Injective (quaternionMulVecLinear (columnExtension v k))
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have he : columnExtension v k *ᵥ x = 0 := hx
  have hh := congrFun he k
  rw [columnExtension_mulVec] at hh
  simp only [Pi.single_eq_same, Pi.zero_apply] at hh
  have hvx : v k * x k = 0 := by
    calc
      v k * x k = x k + (v k - 1) * x k := by noncomm_ring
      _ = 0 := hh
  have hxk : x k = 0 := (mul_eq_zero.mp hvx).resolve_left hk
  funext i
  have hi := congrFun he i
  rw [columnExtension_mulVec] at hi
  simpa only [hxk, mul_zero, add_zero] using hi

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem columnExtension_column {n : ℕ} (v : Fin n → Quaternion ℝ) (k : Fin n) :
    columnExtension v k *ᵥ Pi.single k 1 = v := by
  rw [columnExtension_mulVec]
  funext i
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem outer_congruence {n : ℕ} (B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (v : Fin n → Quaternion ℝ) : B * OAI.Analysis.Calculus.Quaternion.outer v * Bᴴ = OAI.Analysis.Calculus.Quaternion.outer (B *ᵥ v) := by
  change B * vecMulVec v (star v) * Bᴴ = vecMulVec (B *ᵥ v) (star (B *ᵥ v))
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinateProjector_eq_outer {n : ℕ} (k : Fin n) :
    coordinateProjector n k = OAI.Analysis.Calculus.Quaternion.outer (Pi.single k (1 : Quaternion ℝ)) := by
  apply Matrix.ext
  intro i j
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp [coordinateProjector, OAI.Analysis.Calculus.Quaternion.outer, hi, hj]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem columnExtension_projector {n : ℕ} (v : Fin n → Quaternion ℝ) (k : Fin n) :
    columnExtension v k * coordinateProjector n k * (columnExtension v k)ᴴ = OAI.Analysis.Calculus.Quaternion.outer v := by
  rw [coordinateProjector_eq_outer, outer_congruence, columnExtension_column]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_add_outer {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) = mooreDet n A +
      t * (mooreDet n (A + OAI.Analysis.Calculus.Quaternion.outer v) - mooreDet n A) := by
  by_cases hv : v = 0
  · subst v
    have hz : OAI.Analysis.Calculus.Quaternion.outer (0 : Fin n → Quaternion ℝ) = 0 := by ext i j <;> simp [OAI.Analysis.Calculus.Quaternion.outer]
    simp only [hz, smul_zero, add_zero, sub_self, mul_zero]
  · obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    let B := columnExtension v k
    obtain ⟨C, hBC⟩ := exists_right_inverse_of_mulVec_injective B
      (columnExtension_mulVec_injective v k hk)
    let D := C * A * Cᴴ
    have hstar : Cᴴ * Bᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hBC, Matrix.conjTranspose_one]
    have hbase : B * D * Bᴴ = A := by
      calc
        B * D * Bᴴ = (B * C) * A * (Cᴴ * Bᴴ) := by simp only [D, Matrix.mul_assoc]
        _ = A := by rw [hBC, hstar, Matrix.one_mul, Matrix.mul_one]
    have hproj : B * coordinateProjector n k * Bᴴ = OAI.Analysis.Calculus.Quaternion.outer v := columnExtension_projector v k
    have hrep (s : ℝ) : B * (D + s • coordinateProjector n k) * Bᴴ = A + s • OAI.Analysis.Calculus.Quaternion.outer v := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hbase, hproj]
    have hf (s : ℝ) : mooreDet n (A + s • OAI.Analysis.Calculus.Quaternion.outer v) = (complexify B).det.re *
        (mooreDet n D + s * (mooreDet n (D + coordinateProjector n k) - mooreDet n D)) := by
      rw [← hrep s, mooreDet_congruence, mooreDet_add_coordinate]
    have h0 := hf 0
    have h1 := hf 1
    simp only [zero_smul, add_zero, zero_mul] at h0
    simp only [one_smul, one_mul] at h1
    linear_combination hf t - (1 - t) * h0 - t * h1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_outer {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) :
    mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer v) = mooreDet n (A + OAI.Analysis.Calculus.Quaternion.outer v) - mooreDet n A := by
  have hc : HasDerivAt (fun s : ℝ ↦ mooreDet n (A + s • OAI.Analysis.Calculus.Quaternion.outer v))
      (mooreDet n (A + OAI.Analysis.Calculus.Quaternion.outer v) - mooreDet n A) 0 := by
    simp_rw [mooreDet_add_outer]
    convert! ((hasDerivAt_id (0 : ℝ)).mul_const
      (mooreDet n (A + OAI.Analysis.Calculus.Quaternion.outer v) - mooreDet n A)).const_add (mooreDet n A) using 1
    simp
  have hd := hasDerivAt_mooreDet_affine A (OAI.Analysis.Calculus.Quaternion.outer v) 0
  simpa only [zero_smul, add_zero] using hd.unique hc

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_add_outer_differential {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) = mooreDet n A + t * mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer v) := by
  rw [mooreDet_add_outer, mooreDifferential_outer]

end OAI.OLinearAlgebra.Moore
end
end WrapFile0336

noncomputable section WrapFile0395
noncomputable section

namespace OAI.OLinearAlgebra.Moore

open Matrix OAI.Analysis.Calculus.Quaternion
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_outer_zero (n : ℕ) (v : Fin (n + 2) → Quaternion ℝ) :
    mooreDet (n + 2) (OAI.Analysis.Calculus.Quaternion.outer v) = 0 := by
  rw [← columnExtension_projector v (0 : Fin (n + 2)), mooreDet_congruence,
    mooreDet_coordinateProjector_zero, mul_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_outer_pencil (n : ℕ)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) (Quaternion ℝ))
    (v : Fin (n + 2) → Quaternion ℝ) (t s : ℝ) :
    mooreDet (n + 2) (t • A + s • OAI.Analysis.Calculus.Quaternion.outer v) =
      t ^ (n + 2) * mooreDet (n + 2) A +
      s * t ^ (n + 1) * mooreDifferential (n + 2) A (OAI.Analysis.Calculus.Quaternion.outer v) := by
  by_cases ht : t = 0
  · simp [ht, mooreDet_smul, mooreDet_outer_zero]
  · have hm : t • A + s • OAI.Analysis.Calculus.Quaternion.outer v = t • (A + (s / t) • OAI.Analysis.Calculus.Quaternion.outer v) := by
      rw [smul_add, smul_smul]
      congr 1
      rw [mul_div_cancel₀ s ht]
    rw [hm, mooreDet_smul, mooreDet_add_outer_differential]
    have hpow : t ^ (n + 2) = t ^ (n + 1) * t := pow_succ t (n + 1)
    rw [hpow]
    field_simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_outer_segment (n : ℕ)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) (Quaternion ℝ))
    (v : Fin (n + 2) → Quaternion ℝ) (t : ℝ) :
    mooreDet (n + 2) (t • A + (1 - t) • OAI.Analysis.Calculus.Quaternion.outer v) =
      t ^ (n + 2) * mooreDet (n + 2) A +
      (1 - t) * t ^ (n + 1) * mooreDifferential (n + 2) A (OAI.Analysis.Calculus.Quaternion.outer v) :=
  mooreDet_outer_pencil n A v t (1 - t)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_mooreDet_outer_segment (n : ℕ)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) (Quaternion ℝ))
    (v : Fin (n + 2) → Quaternion ℝ) :
    (∫ t in (0 : ℝ)..1, mooreDet (n + 2) (t • A + (1 - t) • OAI.Analysis.Calculus.Quaternion.outer v)) =
      mooreDet (n + 2) A / ((n : ℝ) + 3) +
      mooreDifferential (n + 2) A (OAI.Analysis.Calculus.Quaternion.outer v) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  have hf : (fun t : ℝ ↦ mooreDet (n + 2) (t • A + (1 - t) • OAI.Analysis.Calculus.Quaternion.outer v)) =
      fun t ↦ t ^ ((n + 1) + 1) * mooreDet (n + 2) A +
        t ^ (n + 1) * (1 - t) * mooreDifferential (n + 2) A (OAI.Analysis.Calculus.Quaternion.outer v) := by
    funext t
    rw [mooreDet_outer_segment]
    ring
  rw [hf, OAI.Analysis.PDE.Energy.integral_segment]
  norm_num [Nat.cast_add, Nat.cast_one]
  congr 2 <;> ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_outer_nonneg {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ)
    (hA : (complexify A).PosSemidef) : 0 ≤ mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer v) :=
  mooreDifferential_nonneg_of_posSemidef A (OAI.Analysis.Calculus.Quaternion.outer v) hA (complexify_outer_posSemidef v)

end OAI.OLinearAlgebra.Moore
end
end WrapFile0395

noncomputable section WrapFile0990
open scoped Matrix

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def normalShearRow {n : ℕ} (ν : Fin n → Q) (k : Fin n) : Fin n → Q :=
  fun j ↦ if j = k then 0 else star (ν j)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def normalShearNilpotent {n : ℕ} (ν : Fin n → Q) (k : Fin n) : Matrix (Fin n) (Fin n) Q :=
  Matrix.vecMulVec (Pi.single k 1) (normalShearRow ν k)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalShearNilpotent_sq {n : ℕ} (ν : Fin n → Q) (k : Fin n) :
    normalShearNilpotent ν k * normalShearNilpotent ν k = 0 := by
  apply Matrix.ext
  intro i j
  by_cases hi : i = k
  · subst i
    simp [normalShearNilpotent, normalShearRow, Matrix.mul_apply, Matrix.vecMulVec,
      Pi.single_apply, mul_ite, ite_mul]
  · simp [normalShearNilpotent, Matrix.mul_apply, Matrix.vecMulVec, Pi.single_apply, hi]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def adaptedNormalBasis {n : ℕ} (ν : Fin n → Q) (k : Fin n) : Matrix (Fin n) (Fin n) Q :=
  OAI.OLinearAlgebra.Moore.columnExtension ν k * (1 - normalShearNilpotent ν k)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem adaptedNormalBasis_eq {n : ℕ} (ν : Fin n → Q) (k : Fin n) :
    adaptedNormalBasis ν k = OAI.OLinearAlgebra.Moore.columnExtension ν k - Matrix.vecMulVec ν (normalShearRow ν k) := by
  unfold adaptedNormalBasis normalShearNilpotent
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, OAI.OLinearAlgebra.Moore.columnExtension_column]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem adaptedNormalBasis_apply {n : ℕ} (ν : Fin n → Q) (k i j : Fin n) :
    adaptedNormalBasis ν k i j =
      if j = k then ν i else (if i = j then 1 else 0) - ν i * star (ν j) := by
  rw [adaptedNormalBasis_eq]
  by_cases hj : j = k
  · subst j
    by_cases hi : i = k <;> simp [OAI.OLinearAlgebra.Moore.columnExtension, normalShearRow, Matrix.vecMulVec,
      Pi.single_apply, hi]
  · simp [OAI.OLinearAlgebra.Moore.columnExtension, normalShearRow, Matrix.vecMulVec, Pi.single_apply,
      Matrix.one_apply, hj]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem adaptedNormalBasis_column {n : ℕ} (ν : Fin n → Q) (k : Fin n) :
    (fun i ↦ adaptedNormalBasis ν k i k) = ν := by
  funext i
  simp [adaptedNormalBasis_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem adaptedNormalBasis_tangent {n : ℕ} (ν : Fin n → Q) (k j : Fin n)
    (hν : quaternionPairing ν ν = 1) (hj : j ≠ k) :
    quaternionPairing ν (fun i ↦ adaptedNormalBasis ν k i j) = 0 := by
  simp only [quaternionPairing, adaptedNormalBasis_apply, ite_eq_right hj, mul_sub,
    mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, ← mul_assoc, ← Finset.sum_mul]
  change star (ν j) - quaternionPairing ν ν * star (ν j) = 0
  rw [hν, one_mul, sub_self]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem adaptedNormalBasis_mulVec_injective {n : ℕ} (ν : Fin n → Q) (k : Fin n)
    (hk : ν k ≠ 0) : Function.Injective (Matrix.mulVec (adaptedNormalBasis ν k)) := by
  intro x y hxy
  have hS : (1 + normalShearNilpotent ν k) * (1 - normalShearNilpotent ν k) = 1 := by
    calc
      _ = 1 - normalShearNilpotent ν k * normalShearNilpotent ν k := by noncomm_ring
      _ = 1 := by rw [normalShearNilpotent_sq, sub_zero]
  have heq : (1 - normalShearNilpotent ν k) *ᵥ x =
      (1 - normalShearNilpotent ν k) *ᵥ y := by
    apply OAI.OLinearAlgebra.Moore.columnExtension_mulVec_injective ν k hk
    simpa only [adaptedNormalBasis, Matrix.mulVec_mulVec] using hxy
  have h := congrArg (Matrix.mulVec (1 + normalShearNilpotent ν k)) heq
  simpa only [Matrix.mulVec_mulVec, hS, Matrix.one_mulVec] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem adaptedNormalBasis_right_inverse {n : ℕ} (ν : Fin n → Q) (k : Fin n)
    (hk : ν k ≠ 0) : ∃ C : Matrix (Fin n) (Fin n) Q, adaptedNormalBasis ν k * C = 1 := by
  obtain ⟨C, hC⟩ := OAI.OLinearAlgebra.Moore.exists_right_inverse_of_mulVec_injective (OAI.OLinearAlgebra.Moore.columnExtension ν k)
    (OAI.OLinearAlgebra.Moore.columnExtension_mulVec_injective ν k hk)
  let N := normalShearNilpotent ν k
  have hN : N * N = 0 := normalShearNilpotent_sq ν k
  have hS : (1 - N) * (1 + N) = 1 := by
    calc
      _ = 1 - N * N := by noncomm_ring
      _ = 1 := by rw [hN, sub_zero]
  refine ⟨(1 + N) * C, ?_⟩
  change (OAI.OLinearAlgebra.Moore.columnExtension ν k * (1 - N)) * ((1 + N) * C) = 1
  calc
    _ = OAI.OLinearAlgebra.Moore.columnExtension ν k * ((1 - N) * (1 + N)) * C := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hS, Matrix.mul_one, hC]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionForm_congruence {n : ℕ} (A B : Matrix (Fin n) (Fin n) Q)
    (z : Fin n → Q) : quaternionForm (Bᴴ * A * B) z = quaternionForm A (B *ᵥ z) := by
  simp only [OAI.OLinearAlgebra.Moore.quaternionForm_eq_dotProduct, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, Matrix.mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionPairing_mulVec {n : ℕ} (ν : Fin n → Q)
    (B : Matrix (Fin n) (Fin n) Q) (z : Fin n → Q) :
    quaternionPairing ν (B *ᵥ z) = ∑ j, quaternionPairing ν (fun i ↦ B i j) * z j := by
  simp only [quaternionPairing, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_normal_tangent_basis {n : ℕ} (ν : Fin (n + 1) → Q)
    (hν : quaternionPairing ν ν = 1) :
    ∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) Q,
      (fun i ↦ B i 0) = ν ∧ Function.Injective B.mulVec ∧
      (∀ j : Fin n, quaternionPairing ν (fun i ↦ B i j.succ) = 0) := by
  have hk : ∃ k, ν k ≠ 0 := by
    by_contra he
    push Not at he
    have hz : ν = 0 := funext he
    simp [hz, quaternionPairing] at hν
  obtain ⟨k, hk⟩ := hk
  obtain ⟨C, hC⟩ := adaptedNormalBasis_right_inverse ν k hk
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k
  let B := (adaptedNormalBasis ν k).submatrix id σ
  let D := C.submatrix σ id
  have hBD : B * D = 1 := by
    dsimp only [B, D]
    rw [Matrix.submatrix_mul_equiv, hC]
    rfl
  refine ⟨B, ?_, ?_, ?_⟩
  · simpa only [B, Matrix.submatrix_apply, id_eq, σ, Equiv.swap_apply_left] using
      adaptedNormalBasis_column ν k
  · apply (LinearMap.injective_iff_surjective (f := OAI.OLinearAlgebra.Moore.quaternionMulVecLinear B)).mpr
    intro y
    refine ⟨D *ᵥ y, ?_⟩
    change B *ᵥ (D *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, hBD, Matrix.one_mulVec]
  · intro j
    apply adaptedNormalBasis_tangent ν k (σ j.succ) hν
    have hs : σ 0 = k := Equiv.swap_apply_left _ _
    intro he
    have : j.succ = 0 := σ.injective (he.trans hs.symm)
    exact Fin.succ_ne_zero j this

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0990

noncomputable section WrapFile0514
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Matrix OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Dirichlet
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_identity_matrix {n : ℕ}
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : D.IsHermitian) :
    OAI.OLinearAlgebra.Moore.mooreDifferential n 1 D = ∑ i, (D i i).re := by
  simpa only [OAI.OLinearAlgebra.Moore.mooreDet_identity, Matrix.one_mul, one_mul] using
    OAI.OLinearAlgebra.Moore.mooreDifferential_inverse n 1 D 1 (by simp) hD (by simp) (by simp)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_scalar_identity_add_outer (n : ℕ)
    (v : Fin (n + 2) → Quaternion ℝ) (t lam : ℝ) :
    OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (t • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) (Quaternion ℝ)) + lam • OAI.Analysis.Calculus.Quaternion.outer v) =
      t ^ (n + 2) + lam * t ^ (n + 1) * ∑ i, (OAI.Analysis.Calculus.Quaternion.outer v i i).re := by
  rw [OAI.OLinearAlgebra.Moore.mooreDet_outer_pencil, OAI.OLinearAlgebra.Moore.mooreDet_identity, mul_one,
    mooreDifferential_identity_matrix _ (OAI.Analysis.Calculus.Quaternion.outer_isHermitian v)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem rank_one_barrier_determinant_lower (n : ℕ)
    (A R : Matrix (Fin (n + 2)) (Fin (n + 2)) (Quaternion ℝ))
    (hA : ∃ v, A = OAI.Analysis.Calculus.Quaternion.outer v) {α b lam t : ℝ}
    (hα : 0 < α) (hb : 0 < b) (hlam : 0 ≤ lam)
    (hR : (OAI.OLinearAlgebra.Moore.complexify (R - α • 1)).PosSemidef)
    (htrace : t ≤ ∑ i, (A i i).re) :
    lam * (b * α) ^ (n + 1) * t ≤ OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (lam • A + b • R) := by
  obtain ⟨v, rfl⟩ := hA
  have hbase : (OAI.OLinearAlgebra.Moore.complexify (lam • OAI.Analysis.Calculus.Quaternion.outer v + (b * α) • 1)).PosDef := by
    apply OAI.OLinearAlgebra.Moore.complexify_add_pos_identity _ _ (mul_pos hb hα)
    rw [OAI.OLinearAlgebra.Moore.complexify_real_smul]
    exact (OAI.OLinearAlgebra.Moore.complexify_outer_posSemidef v).smul hlam
  have hd : (OAI.OLinearAlgebra.Moore.complexify ((lam • OAI.Analysis.Calculus.Quaternion.outer v + b • R) -
      (lam • OAI.Analysis.Calculus.Quaternion.outer v + (b * α) • 1))).PosSemidef := by
    have he : (lam • OAI.Analysis.Calculus.Quaternion.outer v + b • R) - (lam • OAI.Analysis.Calculus.Quaternion.outer v + (b * α) • 1) = b • (R - α • 1) := by
      module
    rw [he, OAI.OLinearAlgebra.Moore.complexify_real_smul]
    exact hR.smul hb.le
  have hm := OAI.OLinearAlgebra.Moore.mooreDet_le_of_posSemidef_difference _ _ hbase hd
  rw [add_comm (lam • OAI.Analysis.Calculus.Quaternion.outer v), mooreDet_scalar_identity_add_outer] at hm
  have hp : 0 ≤ lam * (b * α) ^ (n + 1) := by positivity
  have ht := mul_le_mul_of_nonneg_left htrace hp
  have hz : 0 ≤ (b * α) ^ (n + 2) := by positivity
  exact ht.trans ((le_add_of_nonneg_left hz).trans hm)

end OAI.Analysis.PDE.Concentration
end
end WrapFile0514

noncomputable section WrapFile0791
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem rank_one_quadratic_determinant_upper (n : ℕ)
    (v : Fin (n + 2) → Quaternion ℝ) {α lam C : ℝ}
    (hα : 0 ≤ α) (hal : α ≤ lam)
    (htrace : (∑ i, (OAI.Analysis.Calculus.Quaternion.outer v i i).re) ≤ C) :
    OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (lam • OAI.Analysis.Calculus.Quaternion.outer v + (6 * α) • 1) ≤
      (6 ^ (n + 2) + 6 ^ (n + 1) * C) * lam * α ^ (n + 1) := by
  rw [add_comm (lam • OAI.Analysis.Calculus.Quaternion.outer v), mooreDet_scalar_identity_add_outer]
  have hlam : 0 ≤ lam := hα.trans hal
  have htr := mul_le_mul_of_nonneg_left htrace
    (show 0 ≤ lam * (6 * α) ^ (n + 1) by positivity)
  have hp := mul_le_mul_of_nonneg_right hal
    (show 0 ≤ (6 : ℝ) ^ (n + 2) * α ^ (n + 1) by positivity)
  rw [mul_pow, mul_pow, pow_succ α (n + 1)]
  simp only [mul_pow] at htr
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_quadratic_barrier_coefficient (n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (lam m : ℝ), 0 < lam → 0 ≤ m → m ≤ lam ^ (n + 1) →
      let α := c * m ^ (1 / ((n : ℝ) + 1))
      α ≤ lam ∧ ∀ v : Fin (n + 2) → Quaternion ℝ,
        (∑ i, (OAI.Analysis.Calculus.Quaternion.outer v i i).re) ≤ C →
        OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (lam • OAI.Analysis.Calculus.Quaternion.outer v + (6 * α) • 1) ≤ lam * m / 2 := by
  let D : ℝ := 6 ^ (n + 2) + 6 ^ (n + 1) * C
  have hD : 0 < D := add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  let c : ℝ := (1 / (2 * (D + 1))) ^ (1 / ((n : ℝ) + 1))
  have hden : 0 < 2 * (D + 1) := by positivity
  have hbase : 0 < 1 / (2 * (D + 1)) := one_div_pos.mpr hden
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have root_power (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / ((n : ℝ) + 1))) ^ (n + 1) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num only [Nat.cast_add, Nat.cast_one]
    rw [div_mul_cancel₀ 1 hn.ne', Real.rpow_one]
  have hcpos : 0 < c := Real.rpow_pos_of_pos hbase _
  have hcpow : c ^ (n + 1) = 1 / (2 * (D + 1)) := root_power _ hbase.le
  have hc1 : c ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by omega : n + 1 ≠ 0) zero_le_one
    rw [hcpow, one_pow]
    exact (div_le_one hden).mpr (by linarith)
  refine ⟨c, hcpos, hc1, ?_⟩
  intro lam m hlam hm hml
  dsimp only
  let α := c * m ^ (1 / ((n : ℝ) + 1))
  have hα : 0 ≤ α := mul_nonneg hcpos.le (Real.rpow_nonneg hm _)
  have hapow : α ^ (n + 1) = m / (2 * (D + 1)) := by
    dsimp only [α]
    rw [mul_pow, hcpow, root_power m hm]
    ring
  have ham : α ^ (n + 1) ≤ m := by
    rw [hapow]
    exact (div_le_iff₀ hden).mpr (by nlinarith)
  have hal : α ≤ lam := le_of_pow_le_pow_left₀ (by omega : n + 1 ≠ 0) hlam.le (ham.trans hml)
  refine ⟨hal, ?_⟩
  intro v hv
  apply (rank_one_quadratic_determinant_upper n v hα hal hv).trans
  change D * lam * α ^ (n + 1) ≤ lam * m / 2
  rw [hapow]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  have he : (D * lam * (m / (2 * (D + 1)))) * 2 =
      (D / (D + 1)) * (lam * m) := by field_simp
  rw [he]
  exact mul_le_of_le_one_left (mul_nonneg hlam.le hm)
    ((div_le_one (by positivity : 0 < D + 1)).mpr (by linarith))

end OAI.Analysis.PDE.Concentration
end
end WrapFile0791

noncomputable section WrapFile0402
noncomputable section

namespace OAI.OLinearAlgebra.Moore

open Matrix Set
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_complexDet_invertible {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ)
    (hdet : (M t).det ≠ 0)
    (h : ∀ i j, HasDerivAt (fun s ↦ M s i j) (N i j) t) :
    HasDerivAt (fun s ↦ (M s).det) ((M t).det * ((M t)⁻¹ * N).trace) t := by
  let F : ℝ → Matrix I I ℂ := fun s ↦ (M t)⁻¹ * M s
  have hF : F t = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hdF (i j : I) : HasDerivAt (fun s ↦ F s i j) (((M t)⁻¹ * N) i j) t := by
    simpa only [F, Matrix.mul_apply] using
      HasDerivAt.fun_sum (u := Finset.univ) (fun k _ ↦ (h k j).const_mul ((M t)⁻¹ i k))
  have hd := (hasDerivAt_complexDet_identity F _ t hF hdF).const_mul (M t).det
  have he (s : ℝ) : (M t).det * (F s).det = (M s).det := by
    rw [← Matrix.det_mul]
    simp only [F, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
  simpa only [he] using hd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_sq_eq_complexify_det_of_posDef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (complexify A).PosDef) :
    mooreDet n A ^ 2 = (complexify A).det.re := by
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
  let f : ℝ → ℝ := fun t ↦ mooreDet n (B t) ^ 2 / (complexify (B t)).det.re
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f 0 t := by
    have hm : HasDerivAt (fun s ↦ mooreDet n (B s))
        (mooreDet n (B t) * (((complexify (B t))⁻¹ * complexify D).trace.re / 2)) t := by
      convert! hasDerivAt_mooreDet_affine 1 D t using 1
      exact (mooreDifferential_eq_complex_inverse (B t) D (hBpos t ht) hD).symm
    have he (i j : Fin n × Fin 2) :
        HasDerivAt (fun s ↦ complexify (B s) i j) (complexify D i j) t := by
      simp only [B, complexify_add, complexify_real_smul, Matrix.add_apply, Matrix.smul_apply]
      convert! (hasDerivAt_const t (complexify (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j)).add
        ((hasDerivAt_id t).smul_const (complexify D i j)) using 1
      simp
    have hc := hasDerivAt_complexDet_invertible (fun s ↦ complexify (B s))
      (complexify D) t (hBpos t ht).det_pos.ne' he
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
    change HasDerivAt (fun s ↦ (complexify (B s)).det.re)
      ((complexify (B t)).det * ((complexify (B t))⁻¹ * complexify D).trace).re t at hr
    rw [Complex.mul_re, complexify_det_real, zero_mul, sub_zero] at hr
    have hden : (complexify (B t)).det.re ≠ 0 := (hBpos t ht).det_pos.1.ne'
    change HasDerivAt (fun s ↦ mooreDet n (B s) ^ 2 / (complexify (B s)).det.re) 0 t
    convert! (hm.pow 2).div hr hden using 1
    simp only [Pi.pow_apply]
    field_simp
    ; ring
  have hnorm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (x := 0) (y := 1)
    (fun t ht ↦ (hf t ht).hasDerivWithinAt)
    (C := 0) (fun _ _ ↦ by simp) (by simp) (by simp)
  have h10 : f 1 = f 0 := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by simpa using hnorm) (norm_nonneg _)))
  have hratio : mooreDet n A ^ 2 / (complexify A).det.re = 1 := by
    simpa [f, B, D, mooreDet_identity, complexify_one] using h10
  exact (div_eq_one_iff_eq (hA.det_pos.1.ne')).mp hratio

end OAI.OLinearAlgebra.Moore
end
end WrapFile0402

noncomputable section WrapFile0865
noncomputable section

namespace OAI.OLinearAlgebra.Moore

open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_complexMatrix_of_entries {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s ↦ M s i j) (N i j) t) : HasDerivAt M N t := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦
      (h i j).smul_const (Matrix.single i j (1 : ℂ))))
  convert! hd using 1
  · funext s
    ext i j
    simp [Matrix.sum_apply, Matrix.single, ite_and]
  · ext i j
    simp [Matrix.sum_apply, Matrix.single, ite_and]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_complexMatrix_inverse {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ)
    (hdet : (M t).det ≠ 0) (hM : HasDerivAt M N t) :
    HasDerivAt (fun s ↦ (M s)⁻¹) (-((M t)⁻¹ * N * (M t)⁻¹)) t := by
  have hu : IsUnit (M t) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨u, hu⟩ := hu
  have hui : (↑(u⁻¹) : Matrix I I ℂ) = (M t)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  have hd := (hasFDerivAt_ringInverse (𝕜 := ℝ) u)
  rw [hu] at hd
  have hh := hd.comp_hasDerivAt t hM
  change HasDerivAt (fun s ↦ Ring.inverse (M s))
    (-((↑(u⁻¹) : Matrix I I ℂ) * N * (↑(u⁻¹) : Matrix I I ℂ))) t at hh
  rw [hui] at hh
  simpa only [← Matrix.nonsing_inv_eq_ringInverse] using hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def complexMatrixTraceRealLinear (I : Type*) [Fintype I] : Matrix I I ℂ →ₗ[ℝ] ℝ where
  toFun A := A.trace.re
  map_add' A B := by simp
  map_smul' r A := by simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def complexMatrixTraceRealCLM (I : Type*) [Fintype I] [DecidableEq I] :
    Matrix I I ℂ →L[ℝ] ℝ := (complexMatrixTraceRealLinear I).toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_complexInverseTrace {I : Type*} [Fintype I] [DecidableEq I]
    (M D : ℝ → Matrix I I ℂ) (N E : Matrix I I ℂ) (t : ℝ)
    (hdet : (M t).det ≠ 0) (hM : HasDerivAt M N t) (hD : HasDerivAt D E t) :
    HasDerivAt (fun s ↦ ((M s)⁻¹ * D s).trace.re / 2)
      (((M t)⁻¹ * E).trace.re / 2 -
        ((M t)⁻¹ * N * (M t)⁻¹ * D t).trace.re / 2) t := by
  have hd := (hasDerivAt_complexMatrix_inverse M N t hdet hM).mul hD
  have ht := (complexMatrixTraceRealCLM I).hasFDerivAt.comp_hasDerivAt t hd
  have hh := ht.div_const 2
  convert! hh using 1
  change ((M t)⁻¹ * E).trace.re / 2 -
    ((M t)⁻¹ * N * (M t)⁻¹ * D t).trace.re / 2 =
    (-((M t)⁻¹ * N * (M t)⁻¹) * D t + (M t)⁻¹ * E).trace.re / 2
  simp only [Matrix.neg_mul, Matrix.trace_add, Matrix.trace_neg, Complex.add_re, Complex.neg_re]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complex_inverse_trace_square_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    (A D : Matrix I I ℂ) (hA : A.PosDef) (hD : D.IsHermitian) :
    0 ≤ (A⁻¹ * D * A⁻¹ * D).trace.re := by
  have hp : (D * A⁻¹ * D).PosSemidef := by
    have hDe : Dᴴ = D := hD
    simpa only [hDe] using hA.inv.posSemidef.mul_mul_conjTranspose_same D
  simpa only [Matrix.mul_assoc] using complex_trace_mul_nonneg hA.inv.posSemidef hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionMatrixEntryLinear (a b : Fin 2) : Quaternion ℝ →ₗ[ℝ] ℂ where
  toFun q := quaternionMatrix q a b
  map_add' p q := by rw [quaternionMatrix_add]; rfl
  map_smul' s q := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M a b) (quaternionMatrix_real_smul s q)
    simpa only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionMatrixEntryCLM (a b : Fin 2) : Quaternion ℝ →L[ℝ] ℂ :=
  (quaternionMatrixEntryLinear a b).toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_complexify_of_entries {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D i j) t) :
    HasDerivAt (fun s ↦ complexify (A s)) (complexify D) t := by
  apply hasDerivAt_complexMatrix_of_entries
  rintro ⟨i, a⟩ ⟨j, b⟩
  exact (quaternionMatrixEntryCLM a b).hasFDerivAt.comp_hasDerivAt t (h i j)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_log_mooreDet_complexTrace {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hA : (complexify (A t)).PosDef) (hD : D.IsHermitian)
    (h : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D i j) t) :
    HasDerivAt (fun s ↦ Real.log (mooreDet n (A s)))
      (((complexify (A t))⁻¹ * complexify D).trace.re / 2) t := by
  have hm := mooreDet_pos_of_complexify_posDef (A t) hA
  convert! (hasDerivAt_mooreDet_path n A D t h).log hm.ne' using 1
  rw [mooreDifferential_eq_complex_inverse (A t) D hA hD]
  field_simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_mooreLogSlope {n : ℕ}
    (A D : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hpos : (complexify (A t)).PosDef)
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D t i j) t)
    (hD : ∀ i j, HasDerivAt (fun s ↦ D s i j) (E i j) t) :
    HasDerivAt (fun s ↦ ((complexify (A s))⁻¹ * complexify (D s)).trace.re / 2)
      (((complexify (A t))⁻¹ * complexify E).trace.re / 2 -
        ((complexify (A t))⁻¹ * complexify (D t) *
          (complexify (A t))⁻¹ * complexify (D t)).trace.re / 2) t := by
  exact hasDerivAt_complexInverseTrace (fun s ↦ complexify (A s))
    (fun s ↦ complexify (D s)) (complexify (D t)) (complexify E) t hpos.det_pos.ne'
    (hasDerivAt_complexify_of_entries A (D t) t hA)
    (hasDerivAt_complexify_of_entries D E t hD)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_deriv_log_mooreDet_path {n : ℕ}
    (A D : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hpos : (complexify (A t)).PosDef)
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D t i j) t)
    (hD : ∀ i j, HasDerivAt (fun s ↦ D s i j) (E i j) t)
    (hlocal : ∀ᶠ s in 𝓝 t, (complexify (A s)).PosDef ∧ (D s).IsHermitian ∧
      ∀ i j, HasDerivAt (fun u ↦ A u i j) (D s i j) s) :
    HasDerivAt (deriv (fun s ↦ Real.log (mooreDet n (A s))))
      (((complexify (A t))⁻¹ * complexify E).trace.re / 2 -
        ((complexify (A t))⁻¹ * complexify (D t) *
          (complexify (A t))⁻¹ * complexify (D t)).trace.re / 2) t := by
  apply (hasDerivAt_mooreLogSlope A D E t hpos hA hD).congr_of_eventuallyEq
  filter_upwards [hlocal] with s hs
  exact (hasDerivAt_log_mooreDet_complexTrace A (D s) s hs.1 hs.2.1 hs.2.2).deriv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem deriv_deriv_log_mooreDet_le {n : ℕ}
    (A D : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hpos : (complexify (A t)).PosDef) (hHerm : (D t).IsHermitian)
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D t i j) t)
    (hD : ∀ i j, HasDerivAt (fun s ↦ D s i j) (E i j) t)
    (hlocal : ∀ᶠ s in 𝓝 t, (complexify (A s)).PosDef ∧ (D s).IsHermitian ∧
      ∀ i j, HasDerivAt (fun u ↦ A u i j) (D s i j) s) :
    deriv (deriv (fun s ↦ Real.log (mooreDet n (A s)))) t ≤
      ((complexify (A t))⁻¹ * complexify E).trace.re / 2 := by
  rw [(hasDerivAt_deriv_log_mooreDet_path A D E t hpos hA hD hlocal).deriv]
  exact sub_le_self _ (div_nonneg
    (complex_inverse_trace_square_nonneg _ _ hpos (complexify_isHermitian hHerm))
    (by norm_num))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_second_derivative_bound {n : ℕ}
    (A D : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hpos : (complexify (A t)).PosDef) (hHerm : (D t).IsHermitian) (hE : E.IsHermitian)
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D t i j) t)
    (hD : ∀ i j, HasDerivAt (fun s ↦ D s i j) (E i j) t)
    (hlocal : ∀ᶠ s in 𝓝 t, (complexify (A s)).PosDef ∧ (D s).IsHermitian ∧
      ∀ i j, HasDerivAt (fun u ↦ A u i j) (D s i j) s) :
    mooreDet n (A t) * deriv (deriv (fun s ↦ Real.log (mooreDet n (A s)))) t ≤
      mooreDifferential n (A t) E := by
  rw [mooreDifferential_eq_complex_inverse (A t) E hpos hE]
  exact mul_le_mul_of_nonneg_left
    (deriv_deriv_log_mooreDet_le A D E t hpos hHerm hA hD hlocal)
    (mooreDet_pos_of_complexify_posDef (A t) hpos).le

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_deriv_log_mooreDet_affine {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ) (hD : D.IsHermitian)
    (hpos : (complexify (A + t • D)).PosDef)
    (hlocal : ∀ᶠ s in 𝓝 t, (complexify (A + s • D)).PosDef) :
    HasDerivAt (deriv (fun s ↦ Real.log (mooreDet n (A + s • D))))
      (-((complexify (A + t • D))⁻¹ * complexify D *
          (complexify (A + t • D))⁻¹ * complexify D).trace.re / 2) t := by
  have hentry (s : ℝ) (i j : Fin n) :
      HasDerivAt (fun u ↦ (A + u • D) i j) (D i j) s := by
    convert! (hasDerivAt_const s (A i j)).add ((hasDerivAt_id s).smul_const (D i j)) using 1
    simp
  have hevent : ∀ᶠ s in 𝓝 t, (complexify (A + s • D)).PosDef ∧ D.IsHermitian ∧
      ∀ i j, HasDerivAt (fun u ↦ (A + u • D) i j) (D i j) s := by
    filter_upwards [hlocal] with s hs
    exact ⟨hs, hD, hentry s⟩
  simpa only [complexify_zero, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re,
    zero_div, zero_sub, neg_div] using
    hasDerivAt_deriv_log_mooreDet_path (fun s ↦ A + s • D) (fun _ ↦ D) 0 t
      hpos (hentry t) (fun i j ↦ hasDerivAt_const t (D i j)) hevent

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem concaveOn_log_mooreDet_affine {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (a b : ℝ)
    (hD : D.IsHermitian)
    (hpos : ∀ t ∈ Set.Icc a b, (complexify (A + t • D)).PosDef) :
    ConcaveOn ℝ (Set.Icc a b) (fun t ↦ Real.log (mooreDet n (A + t • D))) := by
  have hfirst (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun s ↦ Real.log (mooreDet n (A + s • D)))
        (((complexify (A + t • D))⁻¹ * complexify D).trace.re / 2) t := by
    apply hasDerivAt_log_mooreDet_complexTrace (fun s ↦ A + s • D) D t (hpos t ht) hD
    intro i j
    convert! (hasDerivAt_const t (A i j)).add ((hasDerivAt_id t).smul_const (D i j)) using 1
    simp
  have hsecond (t : ℝ) (ht : t ∈ interior (Set.Icc a b)) :
      HasDerivAt (deriv (fun s ↦ Real.log (mooreDet n (A + s • D))))
        (-((complexify (A + t • D))⁻¹ * complexify D *
          (complexify (A + t • D))⁻¹ * complexify D).trace.re / 2) t := by
    apply hasDerivAt_deriv_log_mooreDet_affine A D t hD (hpos t (interior_subset ht))
    filter_upwards [isOpen_interior.mem_nhds ht] with s hs
    exact hpos s (interior_subset hs)
  apply concaveOn_of_deriv2_nonpos (convex_Icc a b)
    (fun t ht ↦ (hfirst t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hfirst t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hsecond t ht).differentiableAt.differentiableWithinAt)
  intro t ht
  change deriv (deriv (fun s ↦ Real.log (mooreDet n (A + s • D)))) t ≤ 0
  rw [(hsecond t ht).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (complex_inverse_trace_square_nonneg _ _
      (hpos t (interior_subset ht)) (complexify_isHermitian hD))) (by norm_num)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem convex_complexify_posDef (n : ℕ) :
    Convex ℝ {A : Matrix (Fin n) (Fin n) (Quaternion ℝ) | (complexify A).PosDef} := by
  intro A hA B hB a b ha hb hab
  change (complexify A).PosDef at hA
  change (complexify B).PosDef at hB
  change (complexify (a • A + b • B)).PosDef
  rw [complexify_add, complexify_real_smul, complexify_real_smul]
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    simpa only [ha0, hb1, zero_smul, one_smul, zero_add] using hB
  · exact (hA.smul (lt_of_le_of_ne ha (Ne.symm ha0))).add_posSemidef (hB.posSemidef.smul hb)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem concaveOn_log_mooreDet (n : ℕ) :
    ConcaveOn ℝ {A : Matrix (Fin n) (Fin n) (Quaternion ℝ) | (complexify A).PosDef}
      (fun A ↦ Real.log (mooreDet n A)) := by
  refine ⟨convex_complexify_posDef n, ?_⟩
  intro A hA B hB a b ha hb hab
  have hD : (B - A).IsHermitian :=
    (isHermitian_of_complexify hB.isHermitian).sub (isHermitian_of_complexify hA.isHermitian)
  have hpos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (complexify (A + t • (B - A))).PosDef := by
    have hh := convex_complexify_posDef n hA hB (sub_nonneg.mpr ht.2) ht.1
      (show (1 - t) + t = 1 by ring)
    have he : (1 - t) • A + t • B = A + t • (B - A) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rwa [he] at hh
  have hc := concaveOn_log_mooreDet_affine A (B - A) 0 1 hD hpos
  have hh := hc.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by simp)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by simp) ha hb hab
  have he : A + b • (B - A) = a • A + b • B := by
    have ha' : a = 1 - b := by linarith
    rw [ha', sub_smul, one_smul, smul_sub]
    abel
  have hAB : A + (B - A) = B := by abel
  simpa only [zero_smul, add_zero, one_smul, hAB,
    smul_eq_mul, mul_zero, mul_one, zero_add, he] using hh

end OAI.OLinearAlgebra.Moore
end
end WrapFile0865

noncomputable section WrapFile0413
noncomputable section

namespace OAI.OLinearAlgebra.Moore

open Matrix OAI.Analysis.PDE.Dirichlet
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def normalSplit (n : ℕ) : Fin (n + 1) ≃ Unit ⊕ Fin n where
  toFun := Fin.cases (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ ↦ 0) Fin.succ
  left_inv := by intro i; refine Fin.cases rfl (fun _ ↦ rfl) i
  right_inv := by rintro (a | i); cases a; rfl; rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def complexNormalSplit (n : ℕ) :
    Fin (n + 1) × Fin 2 ≃ (Unit × Fin 2) ⊕ (Fin n × Fin 2) :=
  (Equiv.prodCongr (normalSplit n) (Equiv.refl (Fin 2))).trans
    (Equiv.sumProdDistrib Unit (Fin n) (Fin 2))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def normalBlock {n : ℕ} (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ) :=
  (Matrix.fromBlocks A B C D).submatrix (normalSplit n) (normalSplit n)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem normalBlock_zero_zero {n : ℕ} (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ)) (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : normalBlock A B C D 0 0 = A () () := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem normalBlock_zero_succ {n : ℕ} (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ)) (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (j : Fin n) :
    normalBlock A B C D 0 j.succ = B () j := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem normalBlock_succ_zero {n : ℕ} (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ)) (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (i : Fin n) :
    normalBlock A B C D i.succ 0 = C i () := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem normalBlock_succ_succ {n : ℕ} (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ)) (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (i j : Fin n) :
    normalBlock A B C D i.succ j.succ = D i j := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_one_generic {I : Type*} [DecidableEq I] :
    complexify (1 : Matrix I I (Quaternion ℝ)) = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hij : i = j
  · subst j
    simp [complexify, Matrix.one_apply, quaternionMatrix_one]
  · simp [complexify, hij, quaternionMatrix_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalBlock_mul {n : ℕ}
    (A E : Matrix Unit Unit (Quaternion ℝ))
    (B F : Matrix Unit (Fin n) (Quaternion ℝ))
    (C G : Matrix (Fin n) Unit (Quaternion ℝ))
    (D H : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    normalBlock A B C D * normalBlock E F G H =
      normalBlock (A * E + B * G) (A * F + B * H)
        (C * E + D * G) (C * F + D * H) := by
  unfold normalBlock
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalBlock_star {n : ℕ}
    (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (normalBlock A B C D)ᴴ = normalBlock Aᴴ Cᴴ Bᴴ Dᴴ := by
  simp only [normalBlock, Matrix.conjTranspose_submatrix,
    Matrix.fromBlocks_conjTranspose]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalBlock_one (n : ℕ) :
    normalBlock (1 : Matrix Unit Unit (Quaternion ℝ)) 0 0
      (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) = 1 := by
  simp [normalBlock, Matrix.fromBlocks_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_normalBlock {n : ℕ}
    (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    complexify (normalBlock A B C D) =
      (Matrix.fromBlocks (complexify A) (complexify B) (complexify C) (complexify D)).submatrix
        (complexNormalSplit n) (complexNormalSplit n) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  refine Fin.cases ?_ (fun i ↦ ?_) i <;>
    refine Fin.cases ?_ (fun j ↦ ?_) j <;> rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_normalBlock_det {n : ℕ}
    (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (complexify (normalBlock A B C D)).det =
      (Matrix.fromBlocks (complexify A) (complexify B) (complexify C) (complexify D)).det := by
  rw [complexify_normalBlock, Matrix.det_submatrix_equiv_self]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_normalBlock_upper_det {n : ℕ}
    (B : Matrix Unit (Fin n) (Quaternion ℝ)) :
    (complexify (normalBlock (1 : Matrix Unit Unit (Quaternion ℝ)) B 0
      (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).det = 1 := by
  rw [complexify_normalBlock_det, complexify_one_generic, complexify_one_generic,
    complexify_zero, Matrix.det_fromBlocks_zero₂₁]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def normalDiagonal {n : ℕ} (s : ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  normalBlock (s • (1 : Matrix Unit Unit (Quaternion ℝ))) 0 0 D

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalDiagonal_isHermitian {n : ℕ} (s : ℝ)
    {D : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hD : D.IsHermitian) :
    (normalDiagonal s D).IsHermitian := by
  rw [Matrix.IsHermitian, normalDiagonal, normalBlock_star]
  simp only [quaternionMatrix_conjTranspose_real_smul, Matrix.conjTranspose_one,
    Matrix.conjTranspose_zero]
  rw [hD]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalDiagonal_quaternionForm {n : ℕ} (s : ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (z : Fin (n + 1) → Quaternion ℝ) :
    (OAI.Analysis.PDE.Dirichlet.quaternionForm (normalDiagonal s D) z).re =
      s * Quaternion.normSq (z 0) + (OAI.Analysis.PDE.Dirichlet.quaternionForm D (fun i ↦ z i.succ)).re := by
  have h : OAI.Analysis.PDE.Dirichlet.quaternionForm (normalDiagonal s D) z =
      star (z 0) * (s • (1 : Quaternion ℝ)) * z 0 +
        OAI.Analysis.PDE.Dirichlet.quaternionForm D (fun i ↦ z i.succ) := by
    simp [OAI.Analysis.PDE.Dirichlet.quaternionForm, Fin.sum_univ_succ, normalDiagonal]
  rw [h]
  change (star (z 0) * (s • (1 : Quaternion ℝ)) * z 0).re + _ = _
  congr 1
  simp [Quaternion.star_mul_self]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_normalDiagonal_posDef {n : ℕ} {s : ℝ}
    (hs : 0 < s) (D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : (complexify D).PosDef) : (complexify (normalDiagonal s D)).PosDef := by
  have hDH := isHermitian_of_complexify hD.isHermitian
  apply (complexify_posDef_iff (normalDiagonal_isHermitian s hDH)).mpr
  intro z hz
  rw [normalDiagonal_quaternionForm]
  have hn : 0 ≤ s * Quaternion.normSq (z 0) := mul_nonneg hs.le Quaternion.normSq_nonneg
  have ht := (complexify_posSemidef_iff hDH).mp hD.posSemidef (fun i ↦ z i.succ)
  by_cases htail : (fun i : Fin n ↦ z i.succ) = 0
  · have hz0 : z 0 ≠ 0 := by
      intro he
      apply hz
      funext i
      refine Fin.cases he (fun j ↦ ?_) i
      exact congrFun htail j
    have hp : 0 < Quaternion.normSq (z 0) :=
      lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (Quaternion.normSq_ne_zero.mpr hz0))
    exact add_pos_of_pos_of_nonneg (mul_pos hs hp) ht
  · exact add_pos_of_nonneg_of_pos hn ((complexify_posDef_iff hDH).mp hD _ htail)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_normalDiagonal_one_det {n : ℕ}
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (complexify (normalDiagonal 1 D)).det = (complexify D).det := by
  unfold normalDiagonal
  rw [one_smul, complexify_normalBlock_det, complexify_one_generic,
    complexify_zero, complexify_zero, Matrix.det_fromBlocks_zero₂₁]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_normalDiagonal_one {n : ℕ}
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (complexify D).PosDef) :
    mooreDet (n + 1) (normalDiagonal 1 D) = mooreDet n D := by
  have hp := complexify_normalDiagonal_posDef (by norm_num : (0 : ℝ) < 1) D hD
  have hsq := mooreDet_sq_eq_complexify_det_of_posDef (normalDiagonal 1 D) hp
  rw [complexify_normalDiagonal_one_det] at hsq
  have hsqD := mooreDet_sq_eq_complexify_det_of_posDef D hD
  have ha := mooreDet_pos_of_complexify_posDef (normalDiagonal 1 D) hp
  have hb := mooreDet_pos_of_complexify_posDef D hD
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalDiagonal_add_coordinate {n : ℕ} (s : ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    normalDiagonal s D = normalDiagonal 0 D + s • coordinateProjector (n + 1) 0 := by
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;>
    refine Fin.cases ?_ (fun j ↦ ?_) j <;>
    simp [normalDiagonal, coordinateProjector]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_normalDiagonal_zero {n : ℕ}
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : D.IsHermitian) :
    mooreDet (n + 1) (normalDiagonal 0 D) = 0 := by
  apply mooreDet_zero_of_normalized_kernel (n + 1) (normalDiagonal 0 D)
    (normalDiagonal_isHermitian 0 hD) (Pi.single 0 1) 0 (by simp)
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, normalDiagonal]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_normalDiagonal {n : ℕ} (s : ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (complexify D).PosDef) :
    mooreDet (n + 1) (normalDiagonal s D) = s * mooreDet n D := by
  have h0 := mooreDet_normalDiagonal_zero D (isHermitian_of_complexify hD.isHermitian)
  have h1 : normalDiagonal 0 D + coordinateProjector (n + 1) 0 = normalDiagonal 1 D := by
    simpa using (normalDiagonal_add_coordinate 1 D).symm
  rw [normalDiagonal_add_coordinate, mooreDet_add_coordinate, h0, h1,
    mooreDet_normalDiagonal_one D hD]
  ring

end OAI.OLinearAlgebra.Moore
end
end WrapFile0413

noncomputable section WrapFile0414
noncomputable section

namespace OAI.OLinearAlgebra.Moore

open Matrix OAI.Analysis.PDE.Dirichlet
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionColumn {n : ℕ} (c : Fin n → Quaternion ℝ) :
    Matrix (Fin n) Unit (Quaternion ℝ) := fun i _ ↦ c i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def hermitianBlock {n : ℕ} (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  normalBlock (ell • (1 : Matrix Unit Unit (Quaternion ℝ)))
    (quaternionColumn c)ᴴ (quaternionColumn c) D

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def normalShear {n : ℕ} (B : Matrix Unit (Fin n) (Quaternion ℝ)) :=
  normalBlock (1 : Matrix Unit Unit (Quaternion ℝ)) B 0
    (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hermitianBlock_reconstruct {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)) (hA : A.IsHermitian) :
    A = hermitianBlock (A 0 0).re (fun i ↦ A i.succ 0) (A.submatrix Fin.succ Fin.succ) := by
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
  · change A 0 0 = (A 0 0).re • (1 : Quaternion ℝ)
    rw [← Quaternion.coe_mul_eq_smul, mul_one]
    exact Quaternion.star_eq_self.mp (congrFun (congrFun hA 0) 0)
  · change A 0 j.succ = star (A j.succ 0)
    exact (congrFun (congrFun hA 0) j.succ).symm
  · rfl
  · rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalShear_congruence {n : ℕ} (s : ℝ)
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    normalShear B * normalDiagonal s D * (normalShear B)ᴴ =
      normalBlock (s • 1 + B * D * Bᴴ) (B * D) (D * Bᴴ) D := by
  simp only [normalShear, normalDiagonal, normalBlock_star, normalBlock_mul,
    Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionColumn_pairing {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (c : Fin n → Quaternion ℝ) :
    ((quaternionColumn c)ᴴ * C * quaternionColumn c) () () = OAI.Analysis.PDE.Dirichlet.quaternionForm C c := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, quaternionColumn,
    OAI.Analysis.PDE.Dirichlet.quaternionForm, Finset.sum_mul]
  rw [Finset.sum_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem singleton_hermitian_eq_real (A : Matrix Unit Unit (Quaternion ℝ))
    (hA : A.IsHermitian) : A = (A () ()).re • 1 := by
  have hs : star (A () ()) = A () () := congrFun (congrFun hA ()) ()
  apply Matrix.ext
  rintro ⟨⟩ ⟨⟩
  change A () () = (A () ()).re • (1 : Quaternion ℝ)
  rw [← Quaternion.coe_mul_eq_smul, mul_one]
  exact Quaternion.star_eq_self.mp hs

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionColumn_pairing_real {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : C.IsHermitian)
    (c : Fin n → Quaternion ℝ) :
    (quaternionColumn c)ᴴ * C * quaternionColumn c = (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re • 1 := by
  rw [← quaternionColumn_pairing]
  apply singleton_hermitian_eq_real
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hC, Matrix.mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hermitianBlock_schur_congruence {n : ℕ}
    (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hC : C.IsHermitian) (hDC : D * C = 1) (hCD : C * D = 1) :
    normalShear ((quaternionColumn c)ᴴ * C) *
      normalDiagonal (ell - (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re) D *
        (normalShear ((quaternionColumn c)ᴴ * C))ᴴ = hermitianBlock ell c D := by
  rw [normalShear_congruence]
  have hr : ((quaternionColumn c)ᴴ * C) * D = (quaternionColumn c)ᴴ := by
    rw [Matrix.mul_assoc, hCD, Matrix.mul_one]
  have hl : D * ((quaternionColumn c)ᴴ * C)ᴴ = quaternionColumn c := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hC,
      ← Matrix.mul_assoc, hDC, Matrix.one_mul]
  rw [hr, hl, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hC,
    ← Matrix.mul_assoc, quaternionColumn_pairing_real C hC c]
  rw [← add_smul, sub_add_cancel]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_hermitianBlock {n : ℕ}
    (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : (complexify D).PosDef) (hDC : D * C = 1) (hCD : C * D = 1) :
    mooreDet (n + 1) (hermitianBlock ell c D) =
      (ell - (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re) * mooreDet n D := by
  have hC := isHermitian_of_complexify (complexify_inverse_posDef n D C hD hDC).isHermitian
  have h := mooreDet_congruence (n + 1)
    (normalDiagonal (ell - (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re) D)
    (normalShear ((quaternionColumn c)ᴴ * C))
  rw [hermitianBlock_schur_congruence ell c D C hC hDC hCD] at h
  rw [normalShear, complexify_normalBlock_upper_det, Complex.one_re, one_mul,
    mooreDet_normalDiagonal _ D hD] at h
  exact h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hermitianBlock_normal_entry {n : ℕ}
    (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : (complexify D).PosDef) (hDC : D * C = 1) (hCD : C * D = 1) :
    ell = mooreDet (n + 1) (hermitianBlock ell c D) / mooreDet n D +
      (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re := by
  rw [mooreDet_hermitianBlock ell c D C hD hDC hCD]
  have hm : mooreDet n D ≠ 0 := (mooreDet_pos_of_complexify_posDef D hD).ne'
  field_simp
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hermitianBlock_add_coordinate {n : ℕ} (ell t : ℝ)
    (c : Fin n → Quaternion ℝ) (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    hermitianBlock ell c D + t • coordinateProjector (n + 1) 0 =
      hermitianBlock (ell + t) c D := by
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;>
    refine Fin.cases ?_ (fun j ↦ ?_) j <;>
    simp [hermitianBlock, coordinateProjector, add_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreCofactor_hermitianBlock_normal {n : ℕ}
    (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (complexify D).PosDef) :
    (mooreCofactor (n + 1) (hermitianBlock ell c D) 0 0).re = mooreDet n D := by
  obtain ⟨C,hDC,hCD⟩ := exists_quaternion_inverse_of_complexify_posDef D hD
  rw [mooreCofactor_diag]
  have he := hermitianBlock_add_coordinate ell 1 c D
  simp only [one_smul] at he
  rw [he, mooreDet_hermitianBlock _ _ D C hD hDC hCD,
    mooreDet_hermitianBlock _ _ D C hD hDC hCD]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_normalDiagonal_zero_posSemidef {n : ℕ}
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (complexify D).PosSemidef) :
    (complexify (normalDiagonal 0 D)).PosSemidef := by
  have hDH := isHermitian_of_complexify hD.isHermitian
  apply (complexify_posSemidef_iff (normalDiagonal_isHermitian 0 hDH)).mpr
  intro z
  rw [normalDiagonal_quaternionForm, zero_mul, zero_add]
  exact (complexify_posSemidef_iff hDH).mp hD _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_schur_remainder_posSemidef {n : ℕ}
    (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : (complexify D).PosDef) (hDC : D * C = 1) (hCD : C * D = 1) :
    (complexify (hermitianBlock ell c D -
      (ell - (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re) • coordinateProjector (n + 1) 0)).PosSemidef := by
  have hC := isHermitian_of_complexify (complexify_inverse_posDef n D C hD hDC).isHermitian
  have he : hermitianBlock ell c D -
      (ell - (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re) • coordinateProjector (n + 1) 0 =
        hermitianBlock (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re c D := by
    rw [sub_eq_add_neg, ← neg_smul, hermitianBlock_add_coordinate]
    congr 1
    ring
  rw [he, ← hermitianBlock_schur_congruence _ c D C hC hDC hCD, sub_self,
    complexify_mul, complexify_mul, complexify_star]
  exact (complexify_normalDiagonal_zero_posSemidef D hD.posSemidef).mul_mul_conjTranspose_same _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realTrace_mul_nonneg {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosSemidef) (hB : (complexify B).PosSemidef) :
    0 ≤ realTrace (A * B) := by
  have h := complex_trace_mul_nonneg hA hB
  rw [← complexify_mul, complexify_trace_real] at h
  change 0 ≤ (∑ i, (A * B) i i).re
  simpa only [quaternion_re_sum] using (show 0 ≤ ∑ i, ((A * B) i i).re by linarith)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realTrace_mul_coordinate {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (k : Fin n) :
    realTrace (A * coordinateProjector n k) = (A k k).re := by
  rw [coordinateProjector_eq_single, realTrace_mul_single, mul_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem schur_trace_inequality {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    (hA : (complexify A).PosSemidef) (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : (complexify D).PosDef) (hDC : D * C = 1) (hCD : C * D = 1) :
    (ell - (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re) * (A 0 0).re ≤
      realTrace (A * hermitianBlock ell c D) := by
  have hp := realTrace_mul_nonneg A _ hA
    (complexify_schur_remainder_posSemidef ell c D C hD hDC hCD)
  rw [Matrix.mul_sub, realTrace_sub, Matrix.mul_smul, realTrace_smul,
    realTrace_mul_coordinate] at hp
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem schur_determinant_energy_inequality {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    (hA : (complexify A).PosSemidef) (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (complexify D).PosDef)
    (lambda : ℝ) (hlambda : 0 ≤ lambda)
    (hdet : mooreDet n D = lambda * (A 0 0).re) :
    mooreDet (n + 1) (hermitianBlock ell c D) ≤
      lambda * realTrace (A * hermitianBlock ell c D) := by
  obtain ⟨C,hDC,hCD⟩ := exists_quaternion_inverse_of_complexify_posDef D hD
  have hp := mul_le_mul_of_nonneg_left
    (schur_trace_inequality A hA ell c D C hD hDC hCD) hlambda
  rw [mooreDet_hermitianBlock ell c D C hD hDC hCD, hdet]
  nlinarith

end OAI.OLinearAlgebra.Moore
end
end WrapFile0414

noncomputable section WrapFile0415
noncomputable section

namespace OAI.OLinearAlgebra.Moore

open Matrix Set Filter
open scoped MatrixOrder ComplexOrder Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_hermitianBlock {n : ℕ} (ell : ℝ) (c : Fin n → Quaternion ℝ) :
    Continuous (fun D : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ hermitianBlock ell c D) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_apply j).comp (continuous_apply i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreCofactor_hermitianBlock_normal_posSemidef {n : ℕ}
    (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (complexify D).PosSemidef) :
    (mooreCofactor (n + 1) (hermitianBlock ell c D) 0 0).re = mooreDet n D := by
  let f : ℝ → ℝ := fun t ↦
    mooreDet (n + 1) (hermitianBlock ell c (D + t • 1) + coordinateProjector (n + 1) 0) -
      mooreDet (n + 1) (hermitianBlock ell c (D + t • 1)) - mooreDet n (D + t • 1)
  have hp : Continuous (fun t : ℝ ↦ D + t • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ))) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hb := (continuous_hermitianBlock ell c).comp hp
  have hf : Continuous f :=
    (((continuous_mooreDet (n + 1)).comp (hb.add continuous_const)).sub
      ((continuous_mooreDet (n + 1)).comp hb)).sub ((continuous_mooreDet n).comp hp)
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h := mooreCofactor_hermitianBlock_normal ell c (D + t • 1)
      (complexify_add_pos_identity D hD ht)
    rw [mooreCofactor_diag] at h
    exact sub_eq_zero.mpr h
  have htzero : Tendsto f (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 0)).congr' (by
      filter_upwards [he] with t h
      exact h.symm)
  have hz : f 0 = 0 := tendsto_nhds_unique ht htzero
  rw [mooreCofactor_diag]
  simpa only [f, zero_smul, add_zero, sub_eq_zero] using hz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_mooreDifferential_affine {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (a b : ℝ) :
    (∫ t in a..b, mooreDifferential n (A + t • D) D) =
      mooreDet n (A + b • D) - mooreDet n (A + a • D) := by
  have hp : Continuous (fun t : ℝ ↦ (A + t • D, D)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
  have hc := (continuous_mooreDifferential n).comp hp
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_mooreDet_affine A D t) (hc.intervalIntegrable a b)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_mooreCofactor_pairing {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : D.IsHermitian) (a b : ℝ) :
    (∫ t in a..b, realTrace (mooreCofactor n (A + t • D) * D)) =
      mooreDet n (A + b • D) - mooreDet n (A + a • D) := by
  simp_rw [mooreCofactor_pairing n _ D hD]
  exact integral_mooreDifferential_affine A D a b

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_mooreCofactor_segment {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : D.IsHermitian) :
    (∫ t in (0 : ℝ)..1, realTrace (mooreCofactor n (A + t • D) * D)) =
      mooreDet n (A + D) - mooreDet n A := by
  simpa using integral_mooreCofactor_pairing A D hD 0 1

end OAI.OLinearAlgebra.Moore
end
end WrapFile0415

noncomputable section WrapFile0991
open scoped Matrix ComplexOrder MatrixOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem trailingBlock_posDef {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Q) (hA : A.IsHermitian)
    (hT : ∀ z : Fin (n + 1) → Q, z ≠ 0 → z 0 = 0 → 0 < (quaternionForm A z).re) :
    (OAI.OLinearAlgebra.Moore.complexify (A.submatrix Fin.succ Fin.succ)).PosDef := by
  apply (OAI.OLinearAlgebra.Moore.complexify_posDef_iff (hA.submatrix Fin.succ)).mpr
  intro z hz
  let w : Fin (n + 1) → Q := Fin.cases 0 z
  have hw : w ≠ 0 := by
    intro he
    apply hz
    funext i
    exact congrFun he i.succ
  have hp := hT w hw rfl
  simpa only [quaternionForm, Fin.sum_univ_succ, w, Fin.cases_zero, Fin.cases_succ,
    star_zero, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, Matrix.submatrix_apply] using hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normal_cofactor_pos_of_tangent {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Q) (hA : A.IsHermitian)
    (hT : ∀ z : Fin (n + 1) → Q, z ≠ 0 → z 0 = 0 → 0 < (quaternionForm A z).re) :
    0 < (OAI.OLinearAlgebra.Moore.mooreCofactor (n + 1) A 0 0).re := by
  have hD := trailingBlock_posDef A hA hT
  conv_rhs => rw [OAI.OLinearAlgebra.Moore.hermitianBlock_reconstruct A hA]
  rw [OAI.OLinearAlgebra.Moore.mooreCofactor_hermitianBlock_normal _ _ _ hD]
  exact OAI.OLinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef _ hD

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normal_entry_of_tangent {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Q) (hA : A.IsHermitian)
    (hT : ∀ z : Fin (n + 1) → Q, z ≠ 0 → z 0 = 0 → 0 < (quaternionForm A z).re) :
    ∃ C : Matrix (Fin n) (Fin n) Q,
      A.submatrix Fin.succ Fin.succ * C = 1 ∧
      C * A.submatrix Fin.succ Fin.succ = 1 ∧
      (A 0 0).re = OAI.OLinearAlgebra.Moore.mooreDet (n + 1) A / OAI.OLinearAlgebra.Moore.mooreDet n (A.submatrix Fin.succ Fin.succ) +
        (quaternionForm C (fun i ↦ A i.succ 0)).re := by
  have hD := trailingBlock_posDef A hA hT
  obtain ⟨C, hDC, hCD⟩ := OAI.OLinearAlgebra.Moore.exists_quaternion_inverse_of_complexify_posDef _ hD
  refine ⟨C, hDC, hCD, ?_⟩
  have h := OAI.OLinearAlgebra.Moore.hermitianBlock_normal_entry (A 0 0).re (fun i ↦ A i.succ 0) _ C hD hDC hCD
  rwa [← OAI.OLinearAlgebra.Moore.hermitianBlock_reconstruct A hA] at h

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0991

noncomputable section WrapFile0992
open scoped Matrix ComplexOrder MatrixOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normal_basis_pairing {n : ℕ} (ν : Fin (n + 1) → Q)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) Q)
    (hν : quaternionPairing ν ν = 1) (hcol : (fun i ↦ B i 0) = ν)
    (ht : ∀ j : Fin n, quaternionPairing ν (fun i ↦ B i j.succ) = 0)
    (z : Fin (n + 1) → Q) : quaternionPairing ν (B *ᵥ z) = z 0 := by
  rw [quaternionPairing_mulVec, Fin.sum_univ_succ, hcol, hν]
  simp only [ht, zero_mul, Finset.sum_const_zero, add_zero, one_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normal_basis_dual {n : ℕ} (ν : Fin (n + 1) → Q)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) Q)
    (hν : quaternionPairing ν ν = 1) (hcol : (fun i ↦ B i 0) = ν)
    (ht : ∀ j : Fin n, quaternionPairing ν (fun i ↦ B i j.succ) = 0) :
    Bᴴ *ᵥ ν = Pi.single 0 1 := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change quaternionPairing (fun i ↦ B i 0) ν = _
    rw [hcol, hν]
    simp
  · change quaternionPairing (fun i ↦ B i j.succ) ν = _
    rw [← star_quaternionPairing, ht, star_zero]
    simp [Fin.succ_ne_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_det_adjoint_nonneg {n : ℕ} (B : Matrix (Fin n) (Fin n) Q) :
    0 ≤ (OAI.OLinearAlgebra.Moore.complexify Bᴴ).det.re := by
  rw [← OAI.OLinearAlgebra.Moore.mooreDet_gram]
  apply OAI.OLinearAlgebra.Moore.mooreDet_nonneg_of_complexify_posSemidef
  simp only [Matrix.conjTranspose_conjTranspose, OAI.OLinearAlgebra.Moore.complexify_mul, OAI.OLinearAlgebra.Moore.complexify_star]
  exact Matrix.posSemidef_conjTranspose_mul_self _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_normal_coefficient_pos {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Q) (hA : A.IsHermitian)
    (ν : Fin (n + 1) → Q) (hν : quaternionPairing ν ν = 1)
    (hT : ∀ z : Fin (n + 1) → Q, z ≠ 0 → quaternionPairing ν z = 0 →
      0 < (quaternionForm A z).re) :
    0 < OAI.OLinearAlgebra.Moore.mooreDifferential (n + 1) A (OAI.Analysis.Calculus.Quaternion.outer ν) := by
  obtain ⟨B, hcol, hBi, ht⟩ := exists_normal_tangent_basis ν hν
  have hH : (Bᴴ * A * B).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul B hA
  have hTB : ∀ z : Fin (n + 1) → Q, z ≠ 0 → z 0 = 0 →
      0 < (quaternionForm (Bᴴ * A * B) z).re := by
    intro z hz hz0
    rw [quaternionForm_congruence]
    apply hT _ ?_ ((normal_basis_pairing ν B hν hcol ht z).trans hz0)
    intro he
    apply hz
    apply hBi
    simpa using he
  have hpos := normal_cofactor_pos_of_tangent (Bᴴ * A * B) hH hTB
  have hout : Bᴴ * OAI.Analysis.Calculus.Quaternion.outer ν * B = OAI.OLinearAlgebra.Moore.coordinateProjector (n + 1) 0 := by
    have ho := OAI.OLinearAlgebra.Moore.outer_congruence Bᴴ ν
    simpa only [Matrix.conjTranspose_conjTranspose,
      normal_basis_dual ν B hν hcol ht, OAI.OLinearAlgebra.Moore.coordinateProjector_eq_outer] using ho
  have hsum : Bᴴ * (A + OAI.Analysis.Calculus.Quaternion.outer ν) * B = Bᴴ * A * B + OAI.OLinearAlgebra.Moore.coordinateProjector (n + 1) 0 := by
    rw [Matrix.mul_add, Matrix.add_mul, hout]
  have hdet (D : Matrix (Fin (n + 1)) (Fin (n + 1)) Q) :
      OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (Bᴴ * D * B) = (OAI.OLinearAlgebra.Moore.complexify Bᴴ).det.re * OAI.OLinearAlgebra.Moore.mooreDet (n + 1) D := by
    simpa only [Matrix.conjTranspose_conjTranspose] using OAI.OLinearAlgebra.Moore.mooreDet_congruence (n + 1) D Bᴴ
  rw [OAI.OLinearAlgebra.Moore.mooreCofactor_diag, ← hsum, hdet, hdet] at hpos
  rw [OAI.OLinearAlgebra.Moore.mooreDifferential_outer]
  have hnonneg := complexify_det_adjoint_nonneg B
  by_contra h
  have hdiff : OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (A + OAI.Analysis.Calculus.Quaternion.outer ν) - OAI.OLinearAlgebra.Moore.mooreDet (n + 1) A ≤ 0 := le_of_not_gt h
  have hm := mul_nonpos_of_nonneg_of_nonpos hnonneg hdiff
  nlinarith

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0992

noncomputable section WrapFile0993
open Set
open scoped Matrix ComplexOrder MatrixOrder Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_outer_map {X : Type*} [TopologicalSpace X] {n : ℕ}
    {ν : X → Fin n → Q} (hν : Continuous ν) : Continuous (fun x ↦ OAI.Analysis.Calculus.Quaternion.outer (ν x)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact ((continuous_apply i).comp hν).mul (((continuous_apply j).comp hν).star)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normal_parameter_bound_on_compact {X : Type*} [TopologicalSpace X] {n : ℕ}
    {S : Set X} (hS : IsCompact S)
    {A : X → Matrix (Fin (n + 1)) (Fin (n + 1)) Q} {ν : X → Fin (n + 1) → Q}
    (hA : Continuous A) (hν : Continuous ν)
    (hAH : ∀ x ∈ S, (A x).IsHermitian)
    (hunit : ∀ x ∈ S, quaternionPairing (ν x) (ν x) = 1)
    (ht : ∀ x ∈ S, ∀ z : Fin (n + 1) → Q, z ≠ 0 → quaternionPairing (ν x) z = 0 →
      0 < (quaternionForm (A x) z).re) (F : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, ∀ a : ℝ,
      |OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (A x + a • OAI.Analysis.Calculus.Quaternion.outer (ν x))| ≤ F → |a| ≤ C := by
  by_cases hne : S.Nonempty
  · let c : X → ℝ := fun x ↦ OAI.OLinearAlgebra.Moore.mooreDifferential (n + 1) (A x) (OAI.Analysis.Calculus.Quaternion.outer (ν x))
    have hp : Continuous (fun x ↦ (A x, OAI.Analysis.Calculus.Quaternion.outer (ν x))) :=
      hA.prodMk (continuous_outer_map hν)
    have hc : Continuous c := (OAI.OLinearAlgebra.Moore.continuous_mooreDifferential (n + 1)).comp
      (f := fun x ↦ (A x, OAI.Analysis.Calculus.Quaternion.outer (ν x))) hp
    have hcpos : ∀ x ∈ S, 0 < c x := fun x hx ↦
      moore_normal_coefficient_pos (A x) (hAH x hx) (ν x) (hunit x hx) (ht x hx)
    obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn hne hc.continuousOn
    have hc₀ : 0 < c x₀ := hcpos x₀ hx₀
    obtain ⟨K, hK⟩ := hS.bddAbove_image (((OAI.OLinearAlgebra.Moore.continuous_mooreDet (n + 1)).comp hA).abs.continuousOn)
    let C := (|F| + max K 0 + 1) / c x₀
    have hC : 0 < C := div_pos (by positivity) hc₀
    refine ⟨C, hC, ?_⟩
    intro x hx a hdet
    have hkx : |OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (A x)| ≤ max K 0 :=
      (hK (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    have hcx : c x₀ ≤ c x := hmin hx
    have heq : a * c x = OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (A x + a • OAI.Analysis.Calculus.Quaternion.outer (ν x)) - OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (A x) := by
      rw [OAI.OLinearAlgebra.Moore.mooreDet_add_outer_differential]
      dsimp only [c]
      ring
    have hprod : |a| * c x ≤ |F| + max K 0 := by
      calc
        _ = |a * c x| := by rw [abs_mul, abs_of_pos (hcpos x hx)]
        _ = |OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (A x + a • OAI.Analysis.Calculus.Quaternion.outer (ν x)) - OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (A x)| := congrArg abs heq
        _ ≤ |OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (A x + a • OAI.Analysis.Calculus.Quaternion.outer (ν x))| + |OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (A x)| := abs_sub _ _
        _ ≤ |F| + max K 0 := add_le_add (hdet.trans (le_abs_self F)) hkx
    apply (le_div_iff₀ hc₀).mpr
    exact (mul_le_mul_of_nonneg_left hcx (abs_nonneg a)).trans (hprod.trans (by linarith))
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx
    exact (hne ⟨x, hx⟩).elim

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0993

noncomputable section WrapFile0994
open Set Metric
open scoped Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.Elementwise

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionTangentProjection {n : ℕ} (ν z : Fin n → Q) : Fin n → Q :=
  fun i ↦ z i - ν i * quaternionPairing ν z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionTangentProjection_tangent {n : ℕ} (ν z : Fin n → Q)
    (hν : quaternionPairing ν ν = 1) :
    quaternionPairing ν (quaternionTangentProjection ν z) = 0 := by
  simp only [quaternionTangentProjection, quaternionPairing, mul_sub,
    Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  change quaternionPairing ν z - quaternionPairing ν ν * quaternionPairing ν z = 0
  rw [hν, one_mul, sub_self]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionTangentProjection_of_tangent {n : ℕ} (ν z : Fin n → Q)
    (h : quaternionPairing ν z = 0) : quaternionTangentProjection ν z = z := by
  funext i
  simp [quaternionTangentProjection, h]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_quaternionPairing {X : Type*} [TopologicalSpace X] {n : ℕ}
    {u v : X → Fin n → Q} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ quaternionPairing (u x) (v x)) := by
  unfold quaternionPairing
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_quaternionForm_re {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → Matrix (Fin n) (Fin n) Q} {z : X → Fin n → Q}
    (hA : Continuous A) (hz : Continuous z) :
    Continuous (fun x ↦ (quaternionForm (A x) (z x)).re) := by
  apply Quaternion.continuous_re.comp
  unfold quaternionForm
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_quaternionTangentProjection {X : Type*} [TopologicalSpace X] {n : ℕ}
    {ν z : X → Fin n → Q} (hν : Continuous ν) (hz : Continuous z) :
    Continuous (fun x ↦ quaternionTangentProjection (ν x) (z x)) := by
  have hp := continuous_quaternionPairing hν hz
  unfold quaternionTangentProjection
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def boundedNormalData (n : ℕ) (K L c : ℝ) :
    Set (Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q)) :=
  {p | ‖p.1‖ ≤ K ∧ ‖p.2‖ ≤ L ∧ p.1.IsHermitian ∧ quaternionPairing p.2 p.2 = 1 ∧
    ∀ z, c * (quaternionForm 1 (quaternionTangentProjection p.2 z)).re ≤
      (quaternionForm p.1 (quaternionTangentProjection p.2 z)).re}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_boundedNormalData (n : ℕ) (K L c : ℝ) :
    IsCompact (boundedNormalData n K L c) := by
  apply ((isCompact_closedBall (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q) K).prod
    (isCompact_closedBall (0 : Fin (n + 1) → Q) L)).of_isClosed_subset
  · have hHerm : IsClosed {p :
        Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q) | p.1.IsHermitian} :=
      isClosed_eq (by fun_prop) continuous_fst
    have hpair : IsClosed {p :
        Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q) |
        quaternionPairing p.2 p.2 = 1} :=
      isClosed_eq (continuous_quaternionPairing continuous_snd continuous_snd) continuous_const
    have hf : ∀ z : Fin (n + 1) → Q, IsClosed {p :
        Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q) |
        c * (quaternionForm 1 (quaternionTangentProjection p.2 z)).re ≤
          (quaternionForm p.1 (quaternionTangentProjection p.2 z)).re} := by
      intro z
      have hp : Continuous (fun p : Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q) ↦
          quaternionTangentProjection p.2 z) :=
        continuous_quaternionTangentProjection continuous_snd continuous_const
      exact isClosed_le (continuous_const.mul (continuous_quaternionForm_re continuous_const hp))
        (continuous_quaternionForm_re continuous_fst hp)
    have hq : IsClosed {p :
        Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q) |
        ∀ z, c * (quaternionForm 1 (quaternionTangentProjection p.2 z)).re ≤
          (quaternionForm p.1 (quaternionTangentProjection p.2 z)).re} := by
      have heq : {p :
          Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q) |
          ∀ z, c * (quaternionForm 1 (quaternionTangentProjection p.2 z)).re ≤
            (quaternionForm p.1 (quaternionTangentProjection p.2 z)).re} =
          ⋂ z : Fin (n + 1) → Q, {p :
            Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q) |
            c * (quaternionForm 1 (quaternionTangentProjection p.2 z)).re ≤
              (quaternionForm p.1 (quaternionTangentProjection p.2 z)).re} := by
        ext p
        simp
      rw [heq]
      exact isClosed_iInter hf
    unfold boundedNormalData
    simp only [Set.ofPred_and]
    exact (isClosed_le continuous_fst.norm continuous_const).inter
      ((isClosed_le continuous_snd.norm continuous_const).inter (hHerm.inter (hpair.inter hq)))
  · intro p hp
    exact ⟨by simpa using hp.1, by simpa using hp.2.1⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normal_parameter_bound_of_bounded_data (n : ℕ) (K L c F : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Q)
      (ν : Fin (n + 1) → Q) (a : ℝ),
      ‖A‖ ≤ K → ‖ν‖ ≤ L → A.IsHermitian → quaternionPairing ν ν = 1 →
      (∀ z, quaternionPairing ν z = 0 → c * (quaternionForm 1 z).re ≤ (quaternionForm A z).re) →
      |OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (A + a • OAI.Analysis.Calculus.Quaternion.outer ν)| ≤ F → |a| ≤ C := by
  have hpos : ∀ p ∈ boundedNormalData n K L c, ∀ z : Fin (n + 1) → Q,
      z ≠ 0 → quaternionPairing p.2 z = 0 → 0 < (quaternionForm p.1 z).re := by
    intro p hp z hz ht
    have h := hp.2.2.2.2 z
    rw [quaternionTangentProjection_of_tangent _ _ ht] at h
    have hi : (OAI.OLinearAlgebra.Moore.complexify (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q)).PosDef := by
      rw [OAI.OLinearAlgebra.Moore.complexify_one]
      exact Matrix.PosDef.one
    have hzpos := (OAI.OLinearAlgebra.Moore.complexify_posDef_iff Matrix.isHermitian_one).mp hi z hz
    exact (mul_pos hc hzpos).trans_le h
  obtain ⟨C, hC, hbound⟩ := normal_parameter_bound_on_compact
    (isCompact_boundedNormalData n K L c) continuous_fst continuous_snd
    (fun p hp ↦ hp.2.2.1) (fun p hp ↦ hp.2.2.2.1) hpos F
  refine ⟨C, hC, ?_⟩
  intro A ν a hA hν hAH hunit ht hdet
  apply hbound (A, ν) ?_ a hdet
  refine ⟨hA, hν, hAH, hunit, ?_⟩
  intro z
  exact ht _ (quaternionTangentProjection_tangent ν z hunit)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0994

noncomputable section WrapFile1361
open Set
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem log_mooreDet_support {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosDef) (hB : (OAI.OLinearAlgebra.Moore.complexify B).PosDef) :
    Real.log (OAI.OLinearAlgebra.Moore.mooreDet n B) - Real.log (OAI.OLinearAlgebra.Moore.mooreDet n A) ≤
      OAI.OLinearAlgebra.Moore.mooreDifferential n A (B - A) / OAI.OLinearAlgebra.Moore.mooreDet n A := by
  have hD : (B - A).IsHermitian :=
    (OAI.OLinearAlgebra.Moore.isHermitian_of_complexify hB.isHermitian).sub
      (OAI.OLinearAlgebra.Moore.isHermitian_of_complexify hA.isHermitian)
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (OAI.OLinearAlgebra.Moore.complexify (A + t • (B - A))).PosDef := by
    have hh := OAI.OLinearAlgebra.Moore.convex_complexify_posDef n hA hB (sub_nonneg.mpr ht.2) ht.1
      (show (1 - t) + t = 1 by ring)
    have he : (1 - t) • A + t • B = A + t • (B - A) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rwa [he] at hh
  have hc := OAI.OLinearAlgebra.Moore.concaveOn_log_mooreDet_affine A (B - A) 0 1 hD hpos
  have hentry (i j : Fin n) :
      HasDerivAt (fun t : ℝ ↦ (A + t • (B - A)) i j) ((B - A) i j) 0 := by
    convert! (hasDerivAt_const (0 : ℝ) (A i j)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const ((B - A) i j)) using 1
    simp
  have hder : HasDerivAt (fun t : ℝ ↦ OAI.OLinearAlgebra.Moore.mooreDet n (A + t • (B - A)))
      (OAI.OLinearAlgebra.Moore.mooreDifferential n A (B - A)) 0 := by
    simpa only [zero_smul, add_zero] using
      OAI.OLinearAlgebra.Moore.hasDerivAt_mooreDet_path n (fun t : ℝ ↦ A + t • (B - A)) (B - A) 0 hentry
  have hlog := hder.log (by
    simpa only [zero_smul, add_zero] using (OAI.OLinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef A hA).ne')
  have hs := hc.slope_le_of_hasDerivAt
    (show (0 : ℝ) ∈ Icc 0 1 by simp)
    (show (1 : ℝ) ∈ Icc 0 1 by simp) zero_lt_one hlog
  have hab : A + (B - A) = B := by abel
  simpa [slope, hab] using hs

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1361

noncomputable section WrapFile0337
noncomputable section

namespace OAI.OLinearAlgebra.Moore

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_skewComplexify_entry {n : ℕ} (k : ℕ∞ω) (i j : Fin n × Fin 2) :
    ContDiff ℝ k (fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ skewComplexify A i j) := by
  exact (skewQuaternionEntryCLM i.2 j.2).contDiff.comp
    (contDiff_apply_apply ℝ i.1 j.1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_mooreDet (n : ℕ) (k : ℕ∞ω) : ContDiff ℝ k (mooreDet n) := by
  change ContDiff ℝ k (Complex.reCLM ∘ fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    pfaffian n (skewComplexify A))
  apply (Complex.reCLM.contDiff : ContDiff ℝ k Complex.reCLM).comp
  unfold pfaffian
  apply contDiff_const.mul
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact contDiff_skewComplexify_entry k (σ (i, 0)) (σ (i, 1))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_mooreDifferential_left (n : ℕ) (k : ℕ∞ω)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    ContDiff ℝ k (fun A ↦ mooreDifferential n A D) := by
  change ContDiff ℝ k (Complex.reCLM ∘ fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    pfaffianDifferential n (skewComplexify A) (skewComplexify D))
  apply (Complex.reCLM.contDiff : ContDiff ℝ k Complex.reCLM).comp
  unfold pfaffianDifferential
  apply contDiff_const.mul
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply ContDiff.sum
  intro i _
  apply ContDiff.mul _ contDiff_const
  apply contDiff_prod
  intro j _
  exact contDiff_skewComplexify_entry k (σ (j, 0)) (σ (j, 1))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionDualVector_eq (L : Quaternion ℝ →ₗ[ℝ] ℝ) :
    quaternionDualVector L = L 1 • (1 : Quaternion ℝ) +
      L ⟨0, 1, 0, 0⟩ • (⟨0, 1, 0, 0⟩ : Quaternion ℝ) +
      L ⟨0, 0, 1, 0⟩ • (⟨0, 0, 1, 0⟩ : Quaternion ℝ) +
      L ⟨0, 0, 0, 1⟩ • (⟨0, 0, 0, 1⟩ : Quaternion ℝ) := by
  ext <;> simp [quaternionDualVector]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_rawCofactor (n : ℕ) (k : ℕ∞ω) : ContDiff ℝ k (rawCofactor n) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [rawCofactor, quaternionDualVector_eq]
  apply quaternionStarCLM.contDiff.comp
  change ContDiff ℝ k (fun A ↦
    mooreDifferential n A (single j i 1) • (1 : Quaternion ℝ) +
      mooreDifferential n A (single j i ⟨0, 1, 0, 0⟩) • (⟨0, 1, 0, 0⟩ : Quaternion ℝ) +
      mooreDifferential n A (single j i ⟨0, 0, 1, 0⟩) • (⟨0, 0, 1, 0⟩ : Quaternion ℝ) +
      mooreDifferential n A (single j i ⟨0, 0, 0, 1⟩) • (⟨0, 0, 0, 1⟩ : Quaternion ℝ))
  exact (((contDiff_mooreDifferential_left n k _).smul contDiff_const).add
    ((contDiff_mooreDifferential_left n k _).smul contDiff_const) |>.add
    ((contDiff_mooreDifferential_left n k _).smul contDiff_const)).add
    ((contDiff_mooreDifferential_left n k _).smul contDiff_const)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_mooreCofactor (n : ℕ) (k : ℕ∞ω) : ContDiff ℝ k (mooreCofactor n) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ k (fun A ↦ (1 / 2 : ℝ) •
    (rawCofactor n A i j + star (rawCofactor n A j i)))
  have h₁ := (contDiff_pi.mp (contDiff_pi.mp (contDiff_rawCofactor n k) i)) j
  have h₂ := quaternionStarCLM.contDiff.comp
    ((contDiff_pi.mp (contDiff_pi.mp (contDiff_rawCofactor n k) j)) i)
  exact (contDiff_const : ContDiff ℝ k (fun _ : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    (1 / 2 : ℝ))).smul (h₁.add h₂)

end OAI.OLinearAlgebra.Moore
end
end WrapFile0337

noncomputable section WrapFile0316
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open OAI.Analysis.PDE.Dirichlet
open scoped Matrix Matrix.Norms.Elementwise

section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem thirdDerivative_swap12 (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v u w := by
  have h := ((hf.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt
    (by norm_num)).eq u v
  exact congrArg (fun L => L w) h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_second_apply (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) y v w) x u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply (hH.clm_apply (differentiableAt_const v))
    (differentiableAt_const w), fderiv_clm_apply hH (differentiableAt_const v)]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem thirdDerivative_swap23 (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u w v := by
  have heq : (fun y => fderiv ℝ (fderiv ℝ f) y v w) =ᶠ[nhds x]
      (fun y => fderiv ℝ (fderiv ℝ f) y w v) := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact (hy.isSymmSndFDerivAt (by norm_num)).eq v w
  have h := congrArg (fun L : E →L[ℝ] F => L u) (heq.fderiv_eq (𝕜 := ℝ))
  simpa only [fderiv_second_apply hf] using h

end General

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def thirdCoordinateTensor {m s : ℕ} (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s) (p : Fin m × Fin s) :
    Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ := fun q r =>
  fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x
    (OAI.Analysis.PDE.Dirichlet.coordinateVector p) (OAI.Analysis.PDE.Dirichlet.coordinateVector q) (OAI.Analysis.PDE.Dirichlet.coordinateVector r)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem thirdCoordinateTensor_swap12 {m s : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s} (hf : ContDiffAt ℝ 3 f x) (p q r : Fin m × Fin s) :
    thirdCoordinateTensor f x p q r = thirdCoordinateTensor f x q p r :=
  thirdDerivative_swap12 hf _ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem thirdCoordinateTensor_swap23 {m s : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s} (hf : ContDiffAt ℝ 3 f x) (p q r : Fin m × Fin s) :
    thirdCoordinateTensor f x p q r = thirdCoordinateTensor f x p r q :=
  thirdDerivative_swap23 hf _ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_realHessian {m s : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s} (hf : ContDiffAt ℝ 3 f x) :
    HasFDerivAt (OAI.Analysis.PDE.Dirichlet.realHessian f)
      (ContinuousLinearMap.pi fun q => ContinuousLinearMap.pi fun r =>
        ((fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x).flip (OAI.Analysis.PDE.Dirichlet.coordinateVector q)).flip
          (OAI.Analysis.PDE.Dirichlet.coordinateVector r)) x := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  apply hasFDerivAt_pi.mpr
  intro q
  apply hasFDerivAt_pi.mpr
  intro r
  simpa [OAI.Analysis.PDE.Dirichlet.realHessian] using
    (hH.hasFDerivAt.clm_apply (hasFDerivAt_const (OAI.Analysis.PDE.Dirichlet.coordinateVector q) x)).clm_apply
      (hasFDerivAt_const (OAI.Analysis.PDE.Dirichlet.coordinateVector r) x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_realHessian_coordinate {m s : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s} (hf : ContDiffAt ℝ 3 f x) (p : Fin m × Fin s) :
    fderiv ℝ (OAI.Analysis.PDE.Dirichlet.realHessian f) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) = thirdCoordinateTensor f x p := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he (q r : Fin m × Fin s) :=
    (hH.clm_apply (differentiableAt_const (OAI.Analysis.PDE.Dirichlet.coordinateVector q))).clm_apply
      (differentiableAt_const (OAI.Analysis.PDE.Dirichlet.coordinateVector r))
  change (fderiv ℝ (fun y q r => fderiv ℝ (fderiv ℝ f) y
      (OAI.Analysis.PDE.Dirichlet.coordinateVector q) (OAI.Analysis.PDE.Dirichlet.coordinateVector r)) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) :
      (Fin m × Fin s) → (Fin m × Fin s) → ℝ) =
    fun q r => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x
      (OAI.Analysis.PDE.Dirichlet.coordinateVector p) (OAI.Analysis.PDE.Dirichlet.coordinateVector q) (OAI.Analysis.PDE.Dirichlet.coordinateVector r)
  rw [fderiv_pi (fun q => differentiableAt_pi.mpr (he q))]
  ext q r
  simp only [ContinuousLinearMap.pi_apply]
  rw [fderiv_pi (he q)]
  exact fderiv_second_apply hf _ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def hessianContinuousLinearMap {m s : ℕ} (e : Fin s → Q) :
    Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ →L[ℝ] Matrix (Fin m) (Fin m) Q :=
  (hessianLinearMap e).toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_quaternionHessian {m s : ℕ} (e : Fin s → Q)
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s}
    (hf : ContDiffAt ℝ 3 f x) :
    HasFDerivAt (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f)
      ((hessianContinuousLinearMap e).comp (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.realHessian f) x)) x :=
  (hessianContinuousLinearMap e).hasFDerivAt.comp x
    (hasFDerivAt_realHessian hf).differentiableAt.hasFDerivAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_quaternionHessian_coordinate {m s : ℕ} (e : Fin s → Q)
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s}
    (hf : ContDiffAt ℝ 3 f x) (p : Fin m × Fin s) :
    fderiv ℝ (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) =
      hessianMap e (thirdCoordinateTensor f x p) := by
  rw [(hasFDerivAt_quaternionHessian e hf).fderiv]
  change hessianMap e (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.realHessian f) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = _
  rw [fderiv_realHessian_coordinate hf]

end OAI.Analysis.Calculus.Quaternion
end
end WrapFile0316
