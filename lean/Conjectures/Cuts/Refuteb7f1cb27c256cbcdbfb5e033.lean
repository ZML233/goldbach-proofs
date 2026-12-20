import Mathlib

theorem Conjectures.Cuts.Refuteb7f1cb27c256cbcdbfb5e033 : ¬ (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let A := Polynomial F
      ∀ (M : Matrix (Fin 2) (Fin 2) A),
        M.det ≠ 0 →
        ∃ (U : Matrix (Fin 2) (Fin 2) A),
          IsUnit U.det ∧
          (U * M) 1 0 = 0 ∧
          ((U * M) 0 1 = 0 ∨ ((U * M) 0 1).natDegree < ((U * M) 0 0).natDegree)) := by
  classical
  intro h
  let X := Polynomial.X (R := ZMod 3)
  let M : Matrix (Fin 2) (Fin 2) (Polynomial (ZMod 3)) := !![1, 1; 0, X]
  have hn : M.det ≠ 0 := by
    simp [M, Matrix.det_fin_two, X, Polynomial.X_ne_zero]
  have ho : Odd (Fintype.card (ZMod 3)) := by
    rw [ZMod.card]
    exact ⟨1, rfl⟩
  obtain ⟨U, hU, hzero, hdeg⟩ := h (ZMod 3) ho M hn
  simp [M, Matrix.mul_apply, Fin.sum_univ_two] at hzero hdeg
  rw [Matrix.det_fin_two, hzero, mul_zero, sub_zero] at hU
  have ha : IsUnit (U 0 0) := isUnit_of_mul_isUnit_left hU
  rw [Polynomial.natDegree_eq_zero_of_isUnit ha] at hdeg
  have hh : U 0 0 + U 0 1 * X = 0 := hdeg.resolve_right (Nat.not_lt_zero _)
  have he := congrArg (Polynomial.eval (0 : ZMod 3)) hh
  have hu := ha.map (Polynomial.evalRingHom (0 : ZMod 3))
  apply hu.ne_zero
  simpa [X] using he
