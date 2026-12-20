import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

theorem Conjectures.Goldbach.Hpz56mDefect : (by
  classical
  exact
    ∀ (n : ℕ) (S : Finset (Fin n × Bool)),
      let A : Matrix (Fin n × Bool) (Fin n × Bool) ℚ := Matrix.of fun i j =>
        if i ∈ S ∧ j ∈ S ∧ i.1 = j.1 then (if i = j then 1 else -1) else 0
      A.rank = (Finset.univ.filter (fun i : Fin n => (i,true) ∈ S ∨ (i,false) ∈ S)).card ∧
      (A * A - A).rank = (Finset.univ.filter (fun i : Fin n => (i,true) ∈ S ∧ (i,false) ∈ S)).card) := by
  classical
  intro n S A
  let B := fun (T : Finset (Fin n × Bool)) => (Matrix.of fun i j =>
    if i ∈ T ∧ j ∈ T ∧ i.1 = j.1 then (if i = j then (1:ℚ) else -1) else 0)
  have rankB (T : Finset (Fin n × Bool)) :
      (B T).rank = (Finset.univ.filter (fun i : Fin n => (i,true) ∈ T ∨ (i,false) ∈ T)).card := by
    let w := fun i : Fin n => if (i,true) ∈ T ∨ (i,false) ∈ T then (1:ℚ) else 0
    let r := fun i : Fin n => (i,decide ((i,true) ∈ T))
    have sub : (B T).submatrix r r = Matrix.diagonal w := by
      ext i j
      by_cases h : i = j
      · subst j
        by_cases t : (i,true) ∈ T <;> simp [B,r,w,t]
      · simp [B,r,h]
    have rd : (Matrix.diagonal w).rank = (Finset.univ.filter (fun i : Fin n => (i,true) ∈ T ∨ (i,false) ∈ T)).card := by
      rw [Matrix.rank_diagonal, ← Fintype.card_coe]
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun i => by simp [w]; grind)
    rw [← rd]
    refine le_antisymm ?_ (sub ▸ (B T).rank_submatrix_le r r)
    let U : Matrix (Fin n × Bool) (Fin n) ℚ := Matrix.of fun p k =>
      if p ∈ T ∧ p.1 = k then (if p.2 then 1 else -1) else 0
    have fac : B T = U * Matrix.diagonal w * U.transpose := by
      ext ⟨i,x⟩ ⟨j,y⟩
      rw [Matrix.mul_apply,Finset.sum_eq_single i]
      · simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
        by_cases h : i = j
        · subst j
          cases x <;> cases y <;> by_cases t : (i,true) ∈ T <;> by_cases f : (i,false) ∈ T <;>
            norm_num [U,B,w,t,f]
        · simp [B,U,h,Ne.symm h]
      · intro k _ hk
        simp [Matrix.mul_diagonal,U,Ne.symm hk]
      · simp
    rw [fac]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  refine ⟨rankB S,?_⟩
  let T := S.filter (fun p => (p.1,true) ∈ S ∧ (p.1,false) ∈ S)
  have eq : A * A - A = B T := by
    ext ⟨i,x⟩ ⟨j,y⟩
    rw [Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst j
        cases x <;> cases y <;> by_cases t : (i,true) ∈ S <;> by_cases f : (i,false) ∈ S <;>
          norm_num [A,B,T,t,f,Fintype.sum_bool]
      · simp [A,B,h]
    · intro k _ hk
      simp [A,Ne.symm hk]
    · simp
  rw [eq,rankB]
  congr 1
  ext i
  simp [T]
