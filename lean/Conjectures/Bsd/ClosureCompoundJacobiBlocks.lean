import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

theorem Conjectures.Bsd.ClosureCompoundJacobiBlocks : (by classical exact ∀ {R m n : Type*} [CommRing R] [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n] (A B : Matrix (m ⊕ n) (m ⊕ n) R) (h : A * B = 1), A.det * B.toBlocks₁₁.det = A.toBlocks₂₂.det) := by
  classical
  intro R m n _ _ _ _ _ A B h
  have h' := h
  rw [← Matrix.fromBlocks_toBlocks A, ← Matrix.fromBlocks_toBlocks B,
    Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at h'
  have hm : A * Matrix.fromBlocks B.toBlocks₁₁ 0 B.toBlocks₂₁ (1 : Matrix n n R) =
      Matrix.fromBlocks (1 : Matrix m m R) A.toBlocks₁₂ 0 A.toBlocks₂₂ := by
    conv_lhs => lhs; rw [← Matrix.fromBlocks_toBlocks A]
    rw [Matrix.fromBlocks_multiply, h'.1, h'.2.2.1]
    simp
  have hd := congrArg Matrix.det hm
  simpa only [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one, one_mul] using hd
