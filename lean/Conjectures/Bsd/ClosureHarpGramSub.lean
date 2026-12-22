import Mathlib
open Matrix
open scoped MatrixOrder
set_option maxHeartbeats 1700000 in

theorem Conjectures.Bsd.ClosureHarpGramSub : (by classical exact ∀ {I : Type*} [Fintype I] [DecidableEq I] (A : (Matrix I I ℝ)ˣ) (B : Matrix I I ℝ) {c : ℝ} (hc : 0 ≤ c) (h : c * ((∑ i : I, ∑ j : I, ‖(B * (A⁻¹).val) i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 ≤ 1), ∃ R : Matrix I I ℝ, ((∑ i : I, ∑ j : I, ‖R i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ≤ ((∑ i : I, ∑ j : I, ‖A.val i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ∧ c • (Matrix.transpose B * B) + R * Matrix.transpose R = Matrix.transpose A.val * A.val) := by
  intro I _ _ A B c hc h
  let T := B * (A⁻¹).val
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs,← Real.sqrt_eq_rpow] at h
  change c * (Real.sqrt (∑ i, ∑ j, (T i j)^2))^2 ≤ 1 at h
  rw [Real.sq_sqrt (by positivity)] at h
  have bound (x : I → ℝ) : c * ((B *ᵥ x) ⬝ᵥ (B *ᵥ x)) ≤ (A.val *ᵥ x) ⬝ᵥ (A.val *ᵥ x) := by
    let y := A.val *ᵥ x
    have e : T *ᵥ y = B *ᵥ x := by simp [T,y,mulVec_mulVec,mul_assoc]
    have cs : ∑ i, ((T *ᵥ y) i)^2 ≤ (∑ i, ∑ j, (T i j)^2) * (∑ j, (y j)^2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ (T i) y
    rw [← e]
    change c * ((T *ᵥ y) ⬝ᵥ (T *ᵥ y)) ≤ y ⬝ᵥ y
    simp only [dotProduct,← sq]
    exact (mul_le_mul_of_nonneg_left cs hc).trans (by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (by positivity) h)
  let M := A.valᵀ * A.val - c • (Bᵀ * B)
  have ps : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · unfold M IsHermitian
      simp
    intro x
    have q (F : Matrix I I ℝ) : x ⬝ᵥ ((Fᵀ * F) *ᵥ x) = (F *ᵥ x) ⬝ᵥ (F *ᵥ x) := by
      rw [← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,transpose_transpose]
    simp only [M,star_trivial,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,q]
    exact sub_nonneg.mpr (bound x)
  obtain ⟨R,e⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp ps.nonneg
  have eq : c • (Bᵀ * B) + R * Rᵀ = A.valᵀ * A.val := by
    have k : M = R * Rᵀ := by simpa [Matrix.star_eq_conjTranspose] using e
    rw [← k];unfold M;abel
  refine ⟨R,?_,eq⟩
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs,← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_comm (f := fun i j => (A.val i j)^2)]
  apply Finset.sum_le_sum
  intro i _
  have q : (c • (Bᵀ * B) + R * Rᵀ) i i = (A.valᵀ * A.val) i i := congrArg (fun F : Matrix I I ℝ => F i i) eq
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,← sq] at q
  exact le_of_le_of_eq (le_add_of_nonneg_left (by positivity)) q
