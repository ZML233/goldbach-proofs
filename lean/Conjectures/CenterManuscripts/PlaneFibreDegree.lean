import Mathlib

theorem Conjectures.CenterManuscripts.PlaneFibreDegree : (
by
  classical
  exact ∀ (p : MvPolynomial (Fin 2) ℚ) (x : ℚ), (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C x, Polynomial.X] p).natDegree ≤ p.totalDegree) := by
  classical
  intro p x
  let g : Fin 2 → Polynomial ℚ := ![Polynomial.C x, Polynomial.X]
  let F := MvPolynomial.eval₂Hom Polynomial.C g
  change (F p).natDegree ≤ p.totalDegree
  have hsumF : F p = ∑ v ∈ p.support, F (MvPolynomial.monomial v (p.coeff v)) := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    exact map_sum F (fun v => MvPolynomial.monomial v (p.coeff v)) p.support
  rw [hsumF]
  refine Polynomial.natDegree_sum_le_of_forall_le (s := p.support) (f := fun v => F (MvPolynomial.monomial v (p.coeff v))) ?_
  intro v hv
  have hdeg_g : ∀ i, (g i).natDegree ≤ 1 := by
    intro i
    fin_cases i <;> simp [g]
  have hdeg_prod : (v.prod fun i k => g i ^ k).natDegree ≤ v.sum (fun _ e => e) := by
    rw [Finsupp.prod]
    calc (∏ i ∈ v.support, g i ^ v i).natDegree
        ≤ ∑ i ∈ v.support, (g i ^ v i).natDegree := Polynomial.natDegree_prod_le (s := v.support) (f := fun i => g i ^ v i)
      _ ≤ ∑ i ∈ v.support, v i := by
          refine Finset.sum_le_sum ?_
          intro i hi
          calc (g i ^ v i).natDegree ≤ v i * (g i).natDegree := Polynomial.natDegree_pow_le
            _ ≤ v i * 1 := Nat.mul_le_mul_left _ (hdeg_g i)
            _ = v i := by omega
      _ = v.sum (fun _ e => e) := by simp [Finsupp.sum]
  calc (F (MvPolynomial.monomial v (p.coeff v))).natDegree
      = (Polynomial.C (p.coeff v) * v.prod fun i k => g i ^ k).natDegree := by
          simp [F, g, MvPolynomial.eval₂Hom_monomial]
    _ ≤ (Polynomial.C (p.coeff v)).natDegree + (v.prod fun i k => g i ^ k).natDegree := Polynomial.natDegree_mul_le
    _ ≤ (0 : ℕ) + (v.prod fun i k => g i ^ k).natDegree := by simp
    _ ≤ v.sum (fun _ e => e) := by simpa using hdeg_prod
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hv
