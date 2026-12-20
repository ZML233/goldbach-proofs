import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Basic.Complex.BigOperators

open scoped BigOperators
open Matrix

private theorem hpz_trace (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    (X.conjTranspose * X).trace.re = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  simp only [Matrix.trace, Complex.re_sum, Matrix.mul_apply, Matrix.diag_apply,
    Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  exact Finset.sum_comm

private theorem hpz_rotate (n : ℕ) (X U V : Matrix (Fin n) (Fin n) ℂ)
    (hu : U * U.conjTranspose = 1) (hv : V * V.conjTranspose = 1) :
    (∑ i, ∑ j, ‖(U.conjTranspose * X * V) i j‖ ^ 2) =
      ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  rw [← hpz_trace, ← hpz_trace]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h : (V.conjTranspose * (X.conjTranspose * U)) * (U.conjTranspose * X * V) =
      V.conjTranspose * (X.conjTranspose * ((U * U.conjTranspose) * (X * V))) := by
    simp only [Matrix.mul_assoc]
  rw [h, hu, one_mul, Matrix.trace_mul_comm V.conjTranspose]
  have he : (X.conjTranspose * (X * V)) * V.conjTranspose =
      (X.conjTranspose * X) * (V * V.conjTranspose) := by
    simp only [Matrix.mul_assoc]
  rw [he, hv, mul_one]

theorem Conjectures.Goldbach.Hpz50mOverlap : (by
  classical
  exact
    ∀ (n : ℕ) (A B U V : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℝ),
      U.conjTranspose * U = 1 → U * U.conjTranspose = 1 →
      V.conjTranspose * V = 1 → V * V.conjTranspose = 1 →
      A = U * Matrix.diagonal (fun i => (x i : ℂ)) * U.conjTranspose →
      B = V * Matrix.diagonal (fun i => (y i : ℂ)) * V.conjTranspose →
      (∑ i, ∑ j, ‖(U.conjTranspose * V) i j‖^2 * (x i - y j)^2) =
        ∑ i, ∑ j, ‖A i j - B i j‖^2) := by
  classical
  intro n A B U V x y hu hu' hv hv' ha hb
  let D := Matrix.diagonal (fun i => (x i : ℂ))
  let E := Matrix.diagonal (fun i => (y i : ℂ))
  change A = U * D * U.conjTranspose at ha
  change B = V * E * V.conjTranspose at hb
  have hA : U.conjTranspose * A * V = D * (U.conjTranspose * V) := by
    rw [ha]
    calc
      _ = (U.conjTranspose * U) * (D * (U.conjTranspose * V)) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu, one_mul]
  have hB : U.conjTranspose * B * V = (U.conjTranspose * V) * E := by
    rw [hb]
    calc
      _ = (U.conjTranspose * V * E) * (V.conjTranspose * V) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hv, mul_one]
  have hdiff : U.conjTranspose * (A - B) * V =
      D * (U.conjTranspose * V) - (U.conjTranspose * V) * E := by
    rw [mul_sub, sub_mul, hA, hB]
  calc
    _ = ∑ i, ∑ j, ‖(U.conjTranspose * (A-B) * V) i j‖ ^ 2 := by
      rw [hdiff]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [Matrix.sub_apply, D, E, Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [mul_comm (↑(x i) : ℂ), ← mul_sub, ← Complex.ofReal_sub, Complex.norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ = _ := by simpa only [Matrix.sub_apply] using hpz_rotate n (A-B) U V hu' hv'
