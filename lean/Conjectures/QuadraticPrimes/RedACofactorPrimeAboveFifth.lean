import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Conclusion

/-
Write s(p) = log p / log X and u = 999998/29000000. Mark a prime q
dividing n² + 1 just above X^(1/5), so the sum of s(p) over the remaining
prime factors is close to (261/5) u. We test whether all the prime factors
can satisfy s(p) ≤ 1323001/1000000.

Columns and Sieve supply averages for divisor sums on the marked rows.
The test records floor (s(p) / u) for each prime with s(p) ≥ 3u.
Smaller primes contribute through their total logarithmic size and the
share of this sum below 1.44985u. The theorem collected in MainTerm
bounds the main term from below by integrating the test on these profiles.

Coverage proves the pointwise inequality when all labels are below 26.
Otherwise LargeFactor removes a prime with label at least 26 and applies
the upper sieve to the residual set. Corners reduces each residual
profile to a sum over box vertices. Evaluation proves the one-sided
bounds used to compute these sums with integer arithmetic.

In Conclusion, close_account uses the strict comparison
  33446505242309 < 3376607595404709978 / 100000.
Theorem Earns.density then gives positive density above the chosen
threshold, and Shared.common_of_density gives one q with many witnesses.
The gap between 1323001/1000000 and 1323/1000 absorbs n ≤ 2X.
-/

theorem Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth : (∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∃ n p m q : ℕ,
  X < n ∧ n ≤ 2*X ∧ Even n ∧ p.Prime ∧ 1 < m ∧
  n^2 + 1 = p*m ∧ Squarefree (n^2+1) ∧ n^1323 < p^1000 ∧
  q.Prime ∧ q ∣ m ∧ n < q^5) := by
  exact Conjectures.QuadraticPrimes.MarkedCofactor.Profile.Lift.Rosser.Scope.Desk.Engine.Packed.Island.confirmed
