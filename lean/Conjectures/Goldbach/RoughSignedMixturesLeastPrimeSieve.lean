import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Total

-- Signed mixtures by the Codex team (gpt-6.3-astra and gpt-6.2-sol).
set_option maxHeartbeats 1500000 in
theorem Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve : (by
  classical
  exact
    let K := ∏' q : ℕ, if q.Prime ∧ 2 < q then 1 - 1 / ((q:ℝ)-1)^2 else 1
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N → Even N →
    let L := Real.log N
    let A := 1 + Real.log L
    let S := 2 * K * (∏ q ∈ N.primeFactors.filter (fun q => 2 < q),
      ((q:ℝ)-1) / ((q:ℝ)-2))
    let Y := S * N / L^2
    let P := (Finset.Ico 3 N).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ N ∧ p^2 ≤ N)
    let I := fun p : ℕ => (Finset.Ico 1 N).filter (fun n : ℕ =>
      n.minFac = p ∧ p < n ∧ n.Coprime N ∧ Squarefree n ∧ (N-n).Prime)
    let U := fun (t : ℝ) (m : ℕ) =>
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) *
        max (t - Real.log d / L) 0
    let W := fun m : ℕ =>
      1 + (max ((m.divisors.card:ℝ)-4) 0)^2 * A^2 / Real.sqrt L
    ∀ (k : ℕ) (s c : ℕ → Fin k → ℝ),
      (∀ p ∈ P, (∑ i, |c p i|) ≤ 1 ∧
        ∀ i, 0 ≤ s p i ∧ 2*s p i + Real.log p / L ≤ 1/2) →
    let F := fun p n : ℕ => ∑ i, c p i * U (s p i) (n/p)
    let D := fun p : ℕ =>
      ∑ i, ∑ j, c p i * c p j * min (s p i) (s p j)
    (∑ p ∈ P, max (((∑ n ∈ I p, (F p n)^2 / W (n/p)) / Y) -
      D p / ((p:ℝ)-2)) 0) ≤ C * A^4 / Real.sqrt L) := by
  have h := QMix.total
  simp only [QMix.cost, ← mul_div_assoc] at h
  exact h
