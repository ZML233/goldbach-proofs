import Mathlib

noncomputable section

namespace ClosureShearPolarAux

open Matrix

section BlockGlue

variable {I : Type} [Fintype I] [DecidableEq I] (p : I → Bool)

private abbrev SubT : Type := {i : I // p i = true}
private abbrev SubF : Type := {i : I // ¬ p i = true}

private def equivSum : SubT p ⊕ SubF p ≃ I :=
  Equiv.sumCompl (fun i : I => p i = true)

private def glue (M₁ : Matrix (SubT p) (SubT p) ℂ) (M₂ : Matrix (SubF p) (SubF p) ℂ) :
    Matrix I I ℂ :=
  Matrix.reindex (equivSum p) (equivSum p) (Matrix.fromBlocks M₁ 0 0 M₂)

omit [Fintype I] in
private theorem glue_one : glue p 1 1 = 1 := by
  ext i j
  simp [glue, Matrix.fromBlocks_one, Matrix.one_apply]

omit [Fintype I] [DecidableEq I] in
private theorem glue_conjTranspose
    (M₁ : Matrix (SubT p) (SubT p) ℂ) (M₂ : Matrix (SubF p) (SubF p) ℂ) :
    (glue p M₁ M₂).conjTranspose = glue p M₁.conjTranspose M₂.conjTranspose := by
  ext i j
  change (Matrix.fromBlocks M₁ 0 0 M₂).conjTranspose ((equivSum p).symm i) ((equivSum p).symm j) =
    Matrix.fromBlocks M₁.conjTranspose 0 0 M₂.conjTranspose
      ((equivSum p).symm i) ((equivSum p).symm j)
  rw [Matrix.fromBlocks_conjTranspose]
  simp

omit [DecidableEq I] in
private theorem glue_mul
    (M₁ N₁ : Matrix (SubT p) (SubT p) ℂ) (M₂ N₂ : Matrix (SubF p) (SubF p) ℂ) :
    glue p M₁ M₂ * glue p N₁ N₂ = glue p (M₁ * N₁) (M₂ * N₂) := by
  ext i j
  rw [glue, glue, glue, Matrix.mul_apply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  have hsum :
      (∑ k : I,
        Matrix.fromBlocks M₁ 0 0 M₂ ((equivSum p).symm i) ((equivSum p).symm k) *
          Matrix.fromBlocks N₁ 0 0 N₂ ((equivSum p).symm k) ((equivSum p).symm j)) =
      ∑ s : SubT p ⊕ SubF p,
        Matrix.fromBlocks M₁ 0 0 M₂ ((equivSum p).symm i) s *
          Matrix.fromBlocks N₁ 0 0 N₂ s ((equivSum p).symm j) :=
    Equiv.sum_comp (equivSum p).symm (fun s =>
      Matrix.fromBlocks M₁ 0 0 M₂ ((equivSum p).symm i) s *
        Matrix.fromBlocks N₁ 0 0 N₂ s ((equivSum p).symm j))
  rw [hsum, ← Matrix.mul_apply, Matrix.fromBlocks_multiply]
  simp

omit [Fintype I] [DecidableEq I] in
private theorem glue_off_block
    (M₁ : Matrix (SubT p) (SubT p) ℂ) (M₂ : Matrix (SubF p) (SubF p) ℂ)
    (i j : I) (hij : p i ≠ p j) :
    glue p M₁ M₂ i j = 0 := by
  simp only [glue, Matrix.reindex_apply, Matrix.submatrix_apply, equivSum]
  by_cases hi : p i = true <;> by_cases hj : p j = true
  · exact False.elim (hij (hi.trans hj.symm))
  · rw [Equiv.sumCompl_symm_apply_of_pos (p := fun k : I => p k = true) hi,
        Equiv.sumCompl_symm_apply_of_neg (p := fun k : I => p k = true) hj]
    rfl
  · rw [Equiv.sumCompl_symm_apply_of_neg (p := fun k : I => p k = true) hi,
        Equiv.sumCompl_symm_apply_of_pos (p := fun k : I => p k = true) hj]
    rfl
  · exfalso
    cases hpi : p i <;> cases hpj : p j <;> simp_all

private def subTMat (A : Matrix I I ℂ) : Matrix (SubT p) (SubT p) ℂ :=
  fun x y => A x.1 y.1

private def subFMat (A : Matrix I I ℂ) : Matrix (SubF p) (SubF p) ℂ :=
  fun x y => A x.1 y.1

omit [Fintype I] [DecidableEq I] in
private theorem eq_glue_of_blocked (A : Matrix I I ℂ)
    (hA : ∀ i j, p i ≠ p j → A i j = 0) :
    A = glue p (subTMat p A) (subFMat p A) := by
  ext i j
  simp only [glue, Matrix.reindex_apply, Matrix.submatrix_apply, equivSum]
  by_cases hi : p i = true <;> by_cases hj : p j = true
  · rw [Equiv.sumCompl_symm_apply_of_pos (p := fun k : I => p k = true) hi,
        Equiv.sumCompl_symm_apply_of_pos (p := fun k : I => p k = true) hj]
    rfl
  · rw [Equiv.sumCompl_symm_apply_of_pos (p := fun k : I => p k = true) hi,
        Equiv.sumCompl_symm_apply_of_neg (p := fun k : I => p k = true) hj]
    exact hA i j (fun h => hj (h ▸ hi))
  · rw [Equiv.sumCompl_symm_apply_of_neg (p := fun k : I => p k = true) hi,
        Equiv.sumCompl_symm_apply_of_pos (p := fun k : I => p k = true) hj]
    exact hA i j (fun h => hi (h.symm ▸ hj))
  · rw [Equiv.sumCompl_symm_apply_of_neg (p := fun k : I => p k = true) hi,
        Equiv.sumCompl_symm_apply_of_neg (p := fun k : I => p k = true) hj]
    rfl

omit [Fintype I] in
private theorem glue_diagonal_off_diag
    (d₁ : SubT p → ℂ) (d₂ : SubF p → ℂ) {i j : I} (hij : i ≠ j) :
    glue p (Matrix.diagonal d₁) (Matrix.diagonal d₂) i j = 0 := by
  simp only [glue, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hne : (equivSum p).symm i ≠ (equivSum p).symm j :=
    fun h => hij ((equivSum p).symm.injective h)
  rcases hsi : (equivSum p).symm i with xi | xi <;>
    rcases hsj : (equivSum p).symm j with xj | xj
  · have hx : xi ≠ xj := fun h => hne (by rw [hsi, hsj, h])
    exact Matrix.diagonal_apply_ne d₁ hx
  · rfl
  · rfl
  · have hx : xi ≠ xj := fun h => hne (by rw [hsi, hsj, h])
    exact Matrix.diagonal_apply_ne d₂ hx

private theorem hermitian_unitary_diag {J : Type} [Fintype J] [DecidableEq J]
    {B : Matrix J J ℂ} (hB : B.IsHermitian) :
    ∃ (U : Matrix J J ℂ) (d : J → ℂ),
      U.conjTranspose * U = 1 ∧ U.conjTranspose * B * U = Matrix.diagonal d := by
  refine ⟨(hB.eigenvectorUnitary : Matrix J J ℂ), RCLike.ofReal ∘ hB.eigenvalues, ?_, ?_⟩
  · simpa [Matrix.star_eq_conjTranspose] using
      (Unitary.coe_star_mul_self hB.eigenvectorUnitary)
  · simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
      hB.conjStarAlgAut_star_eigenvectorUnitary

private theorem block_diagonalize (A : Matrix I I ℂ)
    (hA_herm : A.IsHermitian) (hA_blk : ∀ i j, p i ≠ p j → A i j = 0) :
    ∃ V : Matrix I I ℂ,
      V.conjTranspose * V = 1 ∧
      (∀ i j, p i ≠ p j → V i j = 0) ∧
      (∀ i j, i ≠ j → (V.conjTranspose * A * V) i j = 0) := by
  have h1 : (subTMat p A).IsHermitian := by
    ext x y
    simpa [subTMat, Matrix.conjTranspose_apply] using congrFun (congrFun hA_herm.eq x.1) y.1
  have h2 : (subFMat p A).IsHermitian := by
    ext x y
    simpa [subFMat, Matrix.conjTranspose_apply] using congrFun (congrFun hA_herm.eq x.1) y.1
  obtain ⟨V₁, d₁, hV₁_u, hV₁_d⟩ := hermitian_unitary_diag h1
  obtain ⟨V₂, d₂, hV₂_u, hV₂_d⟩ := hermitian_unitary_diag h2
  refine ⟨glue p V₁ V₂, ?_, glue_off_block p V₁ V₂, ?_⟩
  · rw [glue_conjTranspose, glue_mul, hV₁_u, hV₂_u, glue_one]
  · intro i j hij
    have hA_eq : A = glue p (subTMat p A) (subFMat p A) := eq_glue_of_blocked p A hA_blk
    have hprod :
        (glue p V₁ V₂).conjTranspose * A * glue p V₁ V₂ =
          glue p (Matrix.diagonal d₁) (Matrix.diagonal d₂) := by
      nth_rw 1 [hA_eq]
      rw [glue_conjTranspose, glue_mul, glue_mul, hV₁_d, hV₂_d]
    rw [hprod]
    exact glue_diagonal_off_diag p d₁ d₂ hij

end BlockGlue

private theorem gram_diag {I : Type} [Fintype I] (M : Matrix I I ℂ) (i : I) :
    (M.conjTranspose * M) i i = ((∑ k : I, ‖M k i‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul']
  norm_cast

theorem polar {I : Type} [Fintype I] [DecidableEq I] {p : I → Bool}
    (K : Matrix I I ℂ) (hskew : K.conjTranspose = -K)
    (hoff : ∀ i j, p i = p j → K i j = 0) :
    ∃ U : Matrix I I ℂ, ∃ V : Matrix I I ℂ, ∃ s : I → ℝ,
      (U.conjTranspose * U = 1) ∧
      (V.conjTranspose * V = 1) ∧
      (∀ i j, p i ≠ p j → V i j = 0) ∧
      (∀ i, 1 ≤ s i) ∧
      (U * Matrix.diagonal (fun i => (s i : ℂ)) = (1 + K) * V) := by
  let A : Matrix I I ℂ := K.conjTranspose * K
  have hA_herm : A.IsHermitian := by
    change (K.conjTranspose * K).conjTranspose = K.conjTranspose * K
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hA_blk : ∀ i j, p i ≠ p j → A i j = 0 := by
    intro i j hij
    dsimp only [A]
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.conjTranspose_apply]
    have hsplit : p k = p i ∨ p k = p j := by
      cases hpi : p i <;> cases hpj : p j <;> cases hpk : p k <;> simp_all
    rcases hsplit with hki | hkj
    · simp [hoff k i hki]
    · simp [hoff k j hkj]
  obtain ⟨V, hV_unit, hV_blk, hV_diag⟩ := block_diagonalize p A hA_herm hA_blk
  let W : Matrix I I ℂ := (1 + K) * V
  have h1K : (1 + K).conjTranspose * (1 + K) = 1 + A := by
    dsimp only [A]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hskew,
        Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    simp only [Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  have hWW : W.conjTranspose * W = 1 + (K * V).conjTranspose * (K * V) := by
    calc
      W.conjTranspose * W
          = V.conjTranspose * ((1 + K).conjTranspose * (1 + K)) * V := by
              simp [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = V.conjTranspose * (1 + A) * V := by rw [h1K]
      _ = V.conjTranspose * V + V.conjTranspose * A * V := by
              simp [Matrix.mul_add, Matrix.add_mul]
      _ = 1 + (K * V).conjTranspose * (K * V) := by
              rw [hV_unit]
              simp [A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hKVA : (K * V).conjTranspose * (K * V) = V.conjTranspose * A * V := by
    simp [A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  let s : I → ℝ := fun i => Real.sqrt (1 + ∑ k : I, ‖(K * V) k i‖ ^ 2)
  have hs_ge : ∀ i, 1 ≤ s i := by
    intro i
    have hsum : (0 : ℝ) ≤ ∑ k : I, ‖(K * V) k i‖ ^ 2 :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs_sq : ∀ i, s i ^ 2 = 1 + ∑ k : I, ‖(K * V) k i‖ ^ 2 := by
    intro i
    have hsum : (0 : ℝ) ≤ ∑ k : I, ‖(K * V) k i‖ ^ 2 :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    exact Real.sq_sqrt (by linarith)
  have hs_ne : ∀ i, (s i : ℂ) ≠ 0 := by
    intro i
    exact Complex.ofReal_ne_zero.mpr (by linarith [hs_ge i])
  let Dinv : Matrix I I ℂ := Matrix.diagonal (fun i => ((s i : ℂ))⁻¹)
  let U : Matrix I I ℂ := W * Dinv
  have hDinv_herm : Dinv.conjTranspose = Dinv := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Dinv, Matrix.conjTranspose_apply]
    · simp [Dinv, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne, hij, Ne.symm hij]
  have hU_unit : U.conjTranspose * U = 1 := by
    have hUU : U.conjTranspose * U = Dinv * (W.conjTranspose * W) * Dinv := by
      calc
        U.conjTranspose * U
            = Dinv.conjTranspose * (W.conjTranspose * W) * Dinv := by
                simp [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Dinv * (W.conjTranspose * W) * Dinv := by rw [hDinv_herm]
    rw [hUU]
    ext i j
    dsimp only [Dinv]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : i = j
    · subst hij
      have hWW_diag : (W.conjTranspose * W) i i = ((s i : ℂ)) ^ 2 := by
        rw [hWW, Matrix.add_apply, Matrix.one_apply_eq, gram_diag]
        have hcast : ((s i ^ 2 : ℝ) : ℂ) = (1 : ℂ) + ↑(∑ k : I, ‖(K * V) k i‖ ^ 2) := by
          exact_mod_cast hs_sq i
        simpa using hcast.symm
      rw [hWW_diag, Matrix.one_apply_eq]
      have hne := hs_ne i
      field_simp [hne]
    · have hWW_off : (W.conjTranspose * W) i j = 0 := by
        rw [hWW, hKVA, Matrix.add_apply, Matrix.one_apply_ne hij, hV_diag i j hij, add_zero]
      rw [hWW_off, Matrix.one_apply_ne hij]
      simp
  have hUD : U * Matrix.diagonal (fun i => (s i : ℂ)) = (1 + K) * V := by
    calc
      U * Matrix.diagonal (fun i => (s i : ℂ))
          = W * (Dinv * Matrix.diagonal (fun i => (s i : ℂ))) := by
              simp [U, Matrix.mul_assoc]
      _ = W * Matrix.diagonal (fun i => ((s i : ℂ))⁻¹ * (s i : ℂ)) := by
              dsimp only [Dinv]
              rw [Matrix.diagonal_mul_diagonal]
      _ = W * 1 := by
              have hdiag : Matrix.diagonal (fun i : I => ((s i : ℂ))⁻¹ * (s i : ℂ)) = 1 := by
                ext i j
                by_cases hij : i = j
                · subst hij
                  simp [inv_mul_cancel₀ (hs_ne i)]
                · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, hij]
              rw [hdiag]
      _ = (1 + K) * V := by simp [W]
  exact ⟨U, V, s, hU_unit, hV_unit, hV_blk, hs_ge, hUD⟩

end ClosureShearPolarAux

end

theorem Conjectures.Bsd.ClosureShearPolar : (by classical exact ∀ {I : Type} [Fintype I] [DecidableEq I] {p : I → Bool} (K : Matrix I I ℂ), Matrix.conjTranspose K = -K → (∀ i j, p i = p j → K i j = 0) → ∃ U : Matrix I I ℂ, ∃ V : Matrix I I ℂ, ∃ s : I → ℝ, (Matrix.conjTranspose U * U = 1) ∧ (Matrix.conjTranspose V * V = 1) ∧ (∀ i j, p i ≠ p j → V i j = 0) ∧ (∀ i, 1 ≤ s i) ∧ (U * Matrix.diagonal (fun i => (s i : ℂ)) = (1 + K) * V)) := by
  classical
  intro I _ _ p K hskew hoff
  exact ClosureShearPolarAux.polar K hskew hoff
