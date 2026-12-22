import Conjectures.Goldbach.RoughAsymmetricMaximalSiftedCovariance.Total

open QCov

-- Mask, Squares and Single with gpt-6.3-astra. Norm, Thin, Product and Diff with gpt-6.2-sol.
-- Private Codex assembly using the verified community results credited in Defs.
set_option maxHeartbeats 900000 in
theorem Conjectures.Goldbach.RoughAsymmetricMaximalSiftedCovariance : (by
  classical
  exact
    let K := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
    ∃ C : ℝ, 0 < C ∧
    ∀ (N U V : ℕ) (η : ℝ), 2 ≤ N → Even N → 1 ≤ U → 1 ≤ V →
      0 < η → η ≤ 1 / 10000 →
      (U:ℝ) * V ≤ (N:ℝ)^(1 - 4*Real.sqrt η) →
    let L := Real.log N
    let z := (N:ℝ)^η
    let S := 2 * K * (∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p:ℝ)-1) / ((p:ℝ)-2))
    let T := (N.totient:ℝ) / N *
      ∏ p ∈ (Finset.range N).filter (fun p : ℕ =>
        p.Prime ∧ 2 < p ∧ ¬ p ∣ N ∧ (p:ℝ) < z), (1 - 1/(p:ℝ))
    let ok := fun n : ℕ => n.Coprime N ∧ Squarefree n ∧
      ∀ p ∈ n.primeFactors, z ≤ (p:ℝ)
    let D := fun R : ℕ => (Finset.Icc 1 R).filter ok
    let M := fun d : ℕ => L / N *
      (((Finset.Ico 1 N).filter (fun n => ok n ∧ d ∣ n)).card : ℝ)
    let δ := Real.exp (-(1 / (16 * Real.sqrt η)))
    let E := (N.divisors.card:ℝ) / (N:ℝ)^(2*Real.sqrt η)
    (∑ d ∈ D (max U V), |M d - L*T/d|) ≤
      C * (δ / η^2 + (1+L)^3 * (E + 1/z)) ∧
    ∀ l r : ℕ → ℕ → ℕ,
      (∀ d ∈ D U, ∀ q ∈ D V, 1 ≤ l d q ∧ l d q ≤ r d q ∧ r d q ≤ N) →
    let H := fun d q : ℕ =>
      (((Finset.Ico (l d q) (r d q)).filter (fun n =>
        ok n ∧ ok (N-n) ∧ d ∣ n ∧ q ∣ N-n)).card : ℝ)
    (∑ d ∈ D U, ∑ q ∈ D V,
       |L^2 * H d q / (S*N) - ((r d q - l d q : ℕ):ℝ)/N * M d * M q|) ≤
      C * (δ / η^4 + (1+L)^10 * (E + 1/Real.sqrt z))) := by
  obtain ⟨C,hc,ht⟩ := QCov.total
  refine ⟨C,hc,?_⟩
  intro N U V η hn hev hu hv he he' h
  have hh := ht N U V η ⟨hn,hev,he,he'⟩ ⟨hu,hv,h⟩
  classical
  have heq (R : ℕ) : D N η R = (Finset.Icc 1 R).filter (fun n =>
      n.Coprime N ∧ Squarefree n ∧ ∀ p : ℕ, p ∈ n.primeFactors → (N:ℝ)^η ≤ (p:ℝ)) := by
    ext
    simp only [D, ok, z, Finset.mem_filter]
  simp only [heq, M, F, H, ratio, T, v, φ, Masked.P, err₁, err₂, A, E, δ, z, S, twin, L, ok] at hh
  dsimp only
  convert hh using 1
  all_goals congr! 60
  all_goals exact congrArg (fun d : DecidablePred _ => @Finset.filter ℕ _ d) (Subsingleton.elim _ _)
