import Mathlib

theorem Conjectures.CenterManuscripts.PlaneShiftDegree : (by
  classical
  exact ∀ (S : Finset ℚ) (c : ℚ) (i : Fin 2), ((![MvPolynomial.X 0, MvPolynomial.C c + (∏ s ∈ S, (MvPolynomial.X 0 - MvPolynomial.C s)) * MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ) i).totalDegree ≤ S.card + 1) := by
  intro S c i
  let P : MvPolynomial (Fin 2) ℚ := ∏ s ∈ S, (MvPolynomial.X 0 - MvPolynomial.C s)
  have hP : P.totalDegree ≤ S.card := by
    unfold P
    refine (MvPolynomial.totalDegree_finsetProd S _).trans ?_
    calc
      _ ≤ ∑ _s ∈ S, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro s _
        exact (MvPolynomial.totalDegree_sub_C_le _ _).trans (MvPolynomial.totalDegree_X _).le
      _ = S.card := by simp
  fin_cases i
  · change (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ).totalDegree ≤ S.card + 1
    rw [MvPolynomial.totalDegree_X]
    omega
  · change (MvPolynomial.C c + P * MvPolynomial.X 1).totalDegree ≤ S.card + 1
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      rw [MvPolynomial.totalDegree_X]
      exact Nat.add_le_add_right hP 1
