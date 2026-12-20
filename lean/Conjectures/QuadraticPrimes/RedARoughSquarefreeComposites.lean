import Conjectures.QuadraticPrimes.GaussianConjugateCoprimeEven
import Conjectures.QuadraticPrimes.LeventLargeFactorCofactor
import Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.Defs
import Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.Branch01
import Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.Branch02
import Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.Branch03
import Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.Branch04
import Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.Branch05
import Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.Branch06
import Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.Branch07
import Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.Branch08

theorem Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites : (∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∃ n p q : ℕ, X < n ∧ n ≤ 2*X ∧ Even n ∧ Squarefree (n^2+1) ∧
  p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n^2+1 ∧ q ∣ n^2+1 ∧
  n^1323 < p^1000 ∧ n < q^5 ∧ q^4 < n) := by
  exact Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.branch08_assemble
    Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.branch01_raw_pair
