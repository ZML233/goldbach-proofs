import Mathlib

theorem Conjectures.CenterManuscripts.PlaneShiftEvaluation : (by
  classical
  exact ∀ (p : MvPolynomial (Fin 2) ℚ) (x y c : ℚ) (S : Finset ℚ), MvPolynomial.aeval ![x,y] (MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.C c + (∏ s ∈ S, (MvPolynomial.X 0 - MvPolynomial.C s)) * MvPolynomial.X 1] p) = MvPolynomial.aeval ![x,c + (∏ s ∈ S, (x-s))*y] p) := by
  intro p x y c S
  rw [MvPolynomial.aeval_bind₁]
  refine congrArg (fun z : Fin 2 → ℚ => MvPolynomial.aeval z p) ?_
  funext i
  fin_cases i <;> simp [map_prod]
