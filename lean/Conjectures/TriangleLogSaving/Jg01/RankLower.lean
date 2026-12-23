import Conjectures.TriangleLogSaving.Jg01.Minor

namespace Conjectures.TriangleLogSaving.Jg01Data
open Matrix
open scoped Matrix BigOperators
noncomputable def signA : Matrix (Fin 179) (↥D) ℝ := fun i x => sign i x.val
noncomputable def basisM : Matrix (Fin 168) (↥D) ℝ := fun i x => signA (pRow i) x
theorem basis_rank_of_cert (w : ∀ j, ColumnWitness j) : basisM.rank=168 := by
  classical
  choose v hv using w
  let M : Matrix (Fin 168) (Fin 168) ℝ := fun i j => (sign (pRow i) (pCol j):ℤ)
  let C : Matrix (Fin 168) (Fin 168) ℝ := fun i j => (v j i :ℤ)
  have hMC : M*C = (17694324:ℝ) • (1:Matrix (Fin 168) (Fin 168) ℝ) := by
    ext i j
    have h := hv j i
    change ∑ k, (sign (pRow i) (pCol k):ℝ)*(v j k:ℝ) = _
    rw [Matrix.smul_apply,Matrix.one_apply]
    by_cases hij : i=j
    · rw [if_pos hij] at h ⊢
      simp only [smul_eq_mul,mul_one]
      exact_mod_cast h
    · rw [if_neg hij] at h ⊢
      simp only [smul_eq_mul,mul_zero]
      exact_mod_cast h
  have hbound := Matrix.rank_mul_le_left M C
  rw [hMC,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num)),Matrix.rank_one,Fintype.card_fin] at hbound
  let c : Fin 168 → ↥D := fun j => ⟨pCol j,pCol_mem j⟩
  have le : M.rank≤basisM.rank := basisM.rank_submatrix_le id c
  have high := basisM.rank_le_card_height
  simp only [Fintype.card_fin] at high
  omega
end Conjectures.TriangleLogSaving.Jg01Data
