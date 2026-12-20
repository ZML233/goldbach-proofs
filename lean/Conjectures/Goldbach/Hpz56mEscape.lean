import Mathlib

theorem Conjectures.Goldbach.Hpz56mEscape : (by
  classical
  exact
    ∀ (n : ℕ) (A E : Matrix (Fin n) (Fin n) ℚ),
      let B := A + E
      let r := (Matrix.fromCols E (A * E)).rank
      (B * B - B).rank ≤ (A * A - A).rank + r ∧
      (A * A - A).rank ≤ (B * B - B).rank + r ∧ r ≤ 2 * E.rank) := by
  classical
  intro n A E B r
  have addRank {ι : Type} [Fintype ι] (X Y : Matrix (Fin n) ι ℚ) :
      (X + Y).rank ≤ X.rank + Y.rank := by
    unfold Matrix.rank
    rw [Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le X.mulVecLin Y.mulVecLin)).trans
      ((Nat.le_add_right _ _).trans
        (Submodule.finrank_sup_add_finrank_inf_eq X.mulVecLin.range Y.mulVecLin.range).le)
  let C := Matrix.fromCols E (A * E)
  let T := Matrix.fromRows (B - 1) (1 : Matrix (Fin n) (Fin n) ℚ)
  have diff : B * B - B = A * A - A + C * T := by
    unfold C T B
    rw [Matrix.fromCols_mul_fromRows]
    noncomm_ring
  refine ⟨?_, ?_, ?_⟩
  · rw [diff]
    exact (addRank _ _).trans (Nat.add_le_add_left (Matrix.rank_mul_le_left C T) _)
  · have rev : A * A - A = B * B - B + C * (-T) := by
      rw [diff, Matrix.mul_neg]
      abel
    rw [rev]
    exact (addRank _ _).trans (Nat.add_le_add_left (Matrix.rank_mul_le_left C (-T)) _)
  · let I : Matrix (Fin n) (Fin n) ℚ := 1
    have splitC : C = E * Matrix.fromCols I (0 : Matrix (Fin n) (Fin n) ℚ) +
        (A * E) * Matrix.fromCols (0 : Matrix (Fin n) (Fin n) ℚ) I := by
      rw [Matrix.mul_fromCols, Matrix.mul_fromCols]
      ext i j
      cases j <;> simp [I, C]
    change C.rank ≤ _
    rw [splitC, two_mul]
    exact (addRank _ _).trans (Nat.add_le_add (Matrix.rank_mul_le_left _ _)
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right A E)))
