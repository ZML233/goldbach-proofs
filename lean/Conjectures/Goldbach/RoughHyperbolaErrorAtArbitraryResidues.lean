import Conjectures.Goldbach.RoughHyperbolaErrorAtArbitraryResidues.Result
import Conjectures.Goldbach.RoughHyperbolaErrorAtArbitraryResidues.Spec


theorem Conjectures.Goldbach.RoughHyperbolaErrorAtArbitraryResidues : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q n L X M Y : ℕ) (f h : ℕ → ℝ), 1 < q →
    let g := Nat.gcd n q
    let Q := q / g
    let V := fun (a b : ℕ) (u : ℕ → ℝ) =>
      |u (a+b)| + ∑ i ∈ Finset.Ico (a+1) (a+b), |u (i+1) - u i|
    |∑ x ∈ Finset.Ioc L (L+X), ∑ y ∈ Finset.Ioc M (M+Y),
      f x * h y * ((if (x*y) % q = n % q then (1:ℝ) else 0) -
      (if Nat.gcd (x*y) q = g then (1:ℝ) else 0) / (Q.totient:ℝ))| ≤
    C * (g.divisors.card:ℝ)^2 * (Q:ℝ)^((1/2:ℝ)+ε) * V L X f * V M Y h) := by
  exact Rhe.result Rhe.analytic
