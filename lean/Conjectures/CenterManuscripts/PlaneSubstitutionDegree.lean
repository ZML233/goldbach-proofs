import Mathlib

theorem Conjectures.CenterManuscripts.PlaneSubstitutionDegree : (by
  classical
  exact ∀ (p : MvPolynomial (Fin 2) ℚ) (g : Fin 2 → MvPolynomial (Fin 2) ℚ) (k : ℕ), (∀ i, (g i).totalDegree ≤ k) → (MvPolynomial.bind₁ g p).totalDegree ≤ p.totalDegree * k) := by
  intro p g k hg
  have hp (i : Fin 2) (n : ℕ) : (g i ^ n).totalDegree ≤ n * k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.succ_mul]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ih (hg i))
  conv_lhs => rw [p.as_sum, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro d hd
  rw [MvPolynomial.bind₁_monomial]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C, zero_add]
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  apply le_trans _ (Nat.mul_le_mul_right k (MvPolynomial.le_totalDegree hd))
  simp only [Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hp i (d i)
