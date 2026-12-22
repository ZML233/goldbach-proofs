import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.Total

open QCov QSgn

-- Codex assembly reuses our verified asymmetric covariance estimates.
-- Conv, Transfer and SignedSquare with gpt-6.3-astra. Prime, SignedNorm and Marginal with gpt-6.2-sol.
set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows : (by
  classical
  exact
    let K := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
    ∃ C : ℝ, 0 < C ∧
    ∀ η ξ : ℝ, 0 < η → η ≤ 1 / 10000 → 0 < ξ → ξ ≤ 1 →
    ∃ N₀ : ℕ, ∀ N U : ℕ, N₀ ≤ N → 2 ≤ N → Even N → 1 ≤ U →
      (U:ℝ) ≤ (N:ℝ)^(1/2 - 2*Real.sqrt η) →
    let L := Real.log N
    let z := (N:ℝ)^η
    let y := (N:ℝ)^ξ
    let S := 2 * K * (∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p:ℝ)-1) / ((p:ℝ)-2))
    let ok := fun n : ℕ => n.Coprime N ∧ Squarefree n ∧
      ∀ p ∈ n.primeFactors, z ≤ (p:ℝ)
    let D := (Finset.Icc 1 U).filter ok
    let M := fun d : ℕ => L / N *
      (((Finset.Ico 1 N).filter (fun n => ok n ∧ d ∣ n)).card : ℝ)
    let P := (Finset.Icc 1 N).filter (fun p : ℕ => p.Prime ∧ y ≤ (p:ℝ))
    ∀ w : ℕ → ℕ → ℝ,
      (∀ p ∈ P, ∀ m ∈ Finset.Icc 1 N, |w p m| ≤ 4 ∧
        (w p m ≠ 0 → p*m < N ∧ (p*m).Coprime N ∧
          ∀ q : ℕ, q.Prime → q ∣ m → y ≤ (q:ℝ))) →
      (∀ m ∈ Finset.Icc 1 N, ∃ V : ℕ → ℝ,
        (∀ p ∈ P, V p ∈ Set.Icc (0:ℝ) (32*L)) ∧
        ∀ p ∈ P, ∀ r ∈ P, p ≤ r → |w p m - w r m| ≤ V r - V p) →
    let Z := fun n : ℕ => ∑ p ∈ P, if p ∣ n then w p (n/p) else 0
    let B := L / N * ∑ p ∈ P, ∑ m ∈ Finset.Icc 1 N, |w p m|
    ∀ l r : ℕ → ℕ, (∀ d ∈ D, 1 ≤ l d ∧ l d ≤ r d ∧ r d ≤ N) →
    let I := fun d : ℕ => Finset.Ico (l d) (r d)
    let H := fun d : ℕ => ∑ n ∈ (I d).filter (fun n =>
      ok (N-n) ∧ d ∣ N-n), Z n
    (∑ d ∈ D, |L^2 * H d / (S*N) - M d * (L/N * ∑ n ∈ I d, Z n)|) ≤
      C * (Real.exp (-(1 / (16 * Real.sqrt η))) * B / η^2 + 1/L^2)) := by
  classical
  obtain ⟨C,hc,ht⟩ := QSgn.total
  refine ⟨C,hc,?_⟩
  intro η ξ he he' hx hx'
  obtain ⟨N₀,h⟩ := ht η ξ he he' hx hx'
  refine ⟨N₀,?_⟩
  intro N U hn hn' hev hu hu'
  dsimp only
  intro w hw hw' l r hb
  have heq : D N η U = (Finset.Icc 1 U).filter (fun n =>
      n.Coprime N ∧ Squarefree n ∧ ∀ p : ℕ, p ∈ n.primeFactors → (N:ℝ)^η ≤ (p:ℝ)) := by
    ext
    simp only [D, ok, z, Finset.mem_filter]
  have hbounds : bounds N U η l r := by
    unfold bounds
    rw [heq]
    exact hb
  have hr := h N hn U ⟨hn',hev,he,he'⟩ ⟨hu,hu'⟩ w ⟨hw,hw'⟩ l r hbounds
  simp only [heq, tgt, Z, P, M, δ, S, twin, L, z, ok, Zsum, wt] at hr
  convert hr using 1
  congr! 60
  all_goals exact congrArg (fun i : DecidablePred _ => @Finset.filter ℕ _ i) (Subsingleton.elim _ _)
