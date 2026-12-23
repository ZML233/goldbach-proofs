import Mathlib
namespace Conjectures.TriangleLogSaving.Jg01Data
open Matrix Module
open scoped Matrix BigOperators
private theorem ranknull {I : Type} {n : ℕ} (A : Matrix I (Fin n) ℝ) :
    A.rank + Module.finrank ℝ A.mulVecLin.ker = n := by
  simpa only [Matrix.rank,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using
    A.mulVecLin.finrank_range_add_finrank_ker
theorem full_rank_of_kernel {I : Type} {n : ℕ} (A : Matrix I (Fin n) ℝ)
    (h : ∀ v, A *ᵥ v=0 → v=0) : A.rank=n := by
  have e := ranknull A
  rw [Matrix.ker_mulVecLin_eq_bot_iff.mpr h,finrank_bot,add_zero] at e
  exact e
private theorem coord_zero {I : Type} {n : ℕ} (A : Matrix I (Fin n) ℝ)
    {j : Fin n} (v : Fin n→ℝ) (hv : A *ᵥ v=0) (h : ∃ t, A t=Pi.single j 1) : v j=0 := by
  obtain ⟨t,ht⟩ := h
  have e := congrFun hv t
  change A t ⬝ᵥ v=0 at e
  rwa [ht,single_one_dotProduct] at e
theorem rank_all_units {I : Type} {n : ℕ} (A : Matrix I (Fin n) ℝ)
    (h : ∀ j, ∃ i, A i=Pi.single j 1) : A.rank=n :=
  full_rank_of_kernel A fun v hv => funext fun j=>coord_zero A v hv (h j)
theorem rank_all_but {I : Type} {n : ℕ} (A : Matrix I (Fin n) ℝ) (p : Fin n)
    (h : ∀ j, j≠p → ∃ i, A i=Pi.single j 1)
    (extra : ∃ i, A i p≠0) : A.rank=n := by
  obtain ⟨i,hi⟩ := extra
  apply full_rank_of_kernel
  intro v hv
  have vanish (j : Fin n) (hj : j≠p) := coord_zero A v hv (h j hj)
  have single : v=Pi.single p (v p) := by
    ext j
    by_cases hj : j=p
    · subst j; simp
    · simp [Pi.single_apply,hj, Ne.symm hj, vanish j hj]
  have e := congrFun hv i
  change A i ⬝ᵥ v=0 at e
  rw [single,dotProduct_single] at e
  have vp := (mul_eq_zero.mp e).resolve_left hi
  rw [single,vp]; simp
theorem rank_missing {I : Type} {n : ℕ} (A : Matrix I (Fin (n+1)) ℝ) (p : Fin (n+1))
    (h : ∀ j, j≠p → ∃ i, A i=Pi.single j 1) (zero : ∀ i, A i p=0) : A.rank=n := by
  classical
  choose g hg using fun (i : Fin n) => h (p.succAbove i) (Fin.succAbove_ne p i)
  have sub : A.submatrix g p.succAbove=(1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    change A (g i) (p.succAbove j) = _
    rw [hg i,Pi.single_apply,Matrix.one_apply]
    simp [Fin.succAbove_right_injective,eq_comm]
  have low := A.rank_submatrix_le g p.succAbove
  rw [sub,Matrix.rank_one,Fintype.card_fin] at low
  have hker : A.mulVecLin.ker≠⊥ := by
    intro bot
    have el := (Matrix.ker_mulVecLin_eq_bot_iff.mp bot) (Pi.single p 1) (by
      rw [Matrix.mulVec_single_one]
      exact funext zero)
    simpa using congrFun el p
  have pos := Submodule.one_le_finrank_iff.mpr hker
  have rn := ranknull A
  omega
theorem rank_product_full {I J : Type} [Fintype J] (T : Matrix I (Fin 168) ℝ)
    (B : Matrix (Fin 168) J ℝ) (hb : B.rank=168) : (T*B).rank=T.rank := by
  have el := Matrix.rank_mul_ge T B
  have le := Matrix.rank_mul_le_left T B
  rw [hb,Fintype.card_fin] at el
  omega
end Conjectures.TriangleLogSaving.Jg01Data
