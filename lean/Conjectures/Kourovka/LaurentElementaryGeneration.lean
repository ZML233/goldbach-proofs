import Conjectures.Kourovka.LaurentElementaryGeneration.Wide
import Conjectures.Kourovka.LaurentElementaryGeneration.Farey
import Conjectures.Kourovka.LaurentElementaryGeneration.Finish

/-
Kourovka Notebook 16.22 (L. Vaserstein). Statement adapted by Goldbach Research
from Formal Conjectures, Kourovka/16_22.lean, revision 3bc39c3ca064f803f3c959ece04039846e6b3b33.

P. Abramenko, arXiv 2612.18728v1, p. 2, announces the positive result with
K.-U. Bux. The argument here is independent. Wide allows primitive linear
diagonals to make column reduction possible over the integers. Farey removes
the auxiliary factors one rational direction at a time. Finish transfers the
result to the Laurent ring and expresses the determinant-one diagonal by
transvections.
-/
theorem Conjectures.Kourovka.LaurentElementaryGeneration : (by
  classical
  exact
    let R := LaurentPolynomial ℤ
    let T := Matrix.SpecialLinearGroup (Fin 2) R
    let U : Set T := {M | ∃ i j : Fin 2, i ≠ j ∧ ∃ c : R,
      (M : Matrix (Fin 2) (Fin 2) R) = Matrix.transvection i j c}
    Subgroup.closure U = ⊤) := by
  exact LaurentSteps.finish LaurentSteps.wide LaurentSteps.descent
