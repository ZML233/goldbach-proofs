import Mathlib

theorem Conjectures.CenterManuscripts.PlaneFibreEvaluation : (by
  classical
  exact ∀ (p : MvPolynomial (Fin 2) ℚ) (x y : ℚ), (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C x, Polynomial.X] p).eval y = MvPolynomial.aeval ![x,y] p) := by
  intro p x y
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, hp]
    fin_cases i <;> simp
