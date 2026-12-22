import Conjectures.Goldbach.RoughExponentialRankMangoldtComparison.Sum

open QRank
-- Rank and Pair with gpt-6.3-astra, Sieve with gpt-6.2-sol, assembled in Codex.
set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.RoughExponentialRankMangoldtComparison : (by
  classical
  exact
    let D := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
    let lam := ArithmeticFunction.vonMangoldt
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N → Even N →
    let L := Real.log N
    let S := 2 * D * (∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p:ℝ)-1) / ((p:ℝ)-2))
    let Y := S * N / L^2
    let I := Finset.Ico 2 (N-1)
    let J := Finset.Icc 1 N
    let ok := fun f : ℕ → ℝ → ℝ =>
      ∀ j ∈ J, (j:ℝ) * |f j 0| ≤ 1 ∧
        ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, |f j x - f j y| ≤ |x-y|
    let R := fun (f : ℕ → ℝ → ℝ) (j n : ℕ) =>
      (∑ d ∈ n.divisors, lam d * f j (Real.log d / L) *
        (lam ^ (j-1)) (n/d)) / (((j-1).factorial:ℝ) * L^j)
    let U := fun (f : ℕ → ℝ → ℝ) (j n : ℕ) =>
      if n.primeFactors.card = j then
        (∏ p ∈ n.primeFactors, Real.log p / Real.log n) *
        ∑ p ∈ n.primeFactors, f j (Real.log p / Real.log n)
      else 0
    let mass := fun B : ℕ → ℕ → ℕ → ℝ =>
      ∑ n ∈ I, ∑ j ∈ J, ∑ k ∈ J, (2:ℝ)^(j+k) * |B n j k|
    ∀ (η : ℝ) (f g : ℕ → ℝ → ℝ), 0 ≤ η → η ≤ 1 → ok f → ok g →
    let good := fun n : ℕ =>
      (N:ℝ) ≤ (n:ℝ)*L^3 ∧ (N:ℝ) ≤ ((N-n:ℕ):ℝ)*L^3 ∧
      Squarefree (n*(N-n)) ∧
      ∀ p ∈ (n*(N-n)).primeFactors, (N:ℝ)^η ≤ (p:ℝ)
    let T := fun n j k : ℕ => R f j n * R g k (N-n)
    let A := fun n j k : ℕ => if good n then U f j n * U g k (N-n) else 0
    mass T ≤ C * Y ∧
    mass (fun n j k => T n j k - A n j k) ≤ C * (η + Real.log L / L) * Y) := by
  have hh := QRank.assembled
  simp only [pair, I, J, R, U, L, twin, fac, rate, good, ok] at hh
  dsimp only
  convert hh using 1
  congr! 40
  exact congrArg (fun d : Decidable _ => @ite ℝ _ d) (Subsingleton.elim _ _)
