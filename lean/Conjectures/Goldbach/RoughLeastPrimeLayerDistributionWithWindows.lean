import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows.Total

-- Codex proof. Prime estimates and Count with gpt-6.2-sol, quadrature and window estimates
-- with gpt-6.3-astra. Verified analytic sources credited in Pnt and Quad.
open Lay
set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    let L := Real.log N
    let X := fun d : ℕ => Real.log d / L
    let I := Set.Icc (0:ℝ) 1
    ∀ η K : ℝ, 0 < η → η ≤ 1/2 → 0 ≤ K →
    let P := (Finset.Ico 2 N).filter (fun p : ℕ =>
      p.Prime ∧ ¬ p ∣ N ∧ (N:ℝ)^η ≤ p ∧ p^2 ≤ N)
    let A := fun p : ℕ => (Finset.Ico 1 N).filter (fun n : ℕ =>
      n.minFac = p ∧ n.Coprime N ∧ Squarefree n ∧
      (N:ℝ) ≤ n * L^3 ∧ (N:ℝ) ≤ (N-n:ℕ) * L^3 ∧
      (n.primeFactors.card = 2 ∨ n.primeFactors.card = 3))
    ∀ (W a b : ℝ → ℝ) (R : ℝ → ℝ → ℝ),
      (∀ x ∈ I, |W x| ≤ 1 ∧ a x ∈ I ∧ b x ∈ I ∧
        (∀ y ∈ I, |R x y| ≤ 1) ∧
        (∀ y ∈ I, ∀ v ∈ I, |R x y - R x v| ≤ K * |y-v|)) →
    let V := fun (x : ℝ) (n p : ℕ) =>
      let y := X (n/p).minFac
      if n.primeFactors.card = 2 then W x
      else if a x ≤ y ∧ y ≤ b x then R x y else 0
    let B := fun (p : ℕ) (t : ℝ) => L / N *
      ∑ n ∈ (A p).filter (fun n : ℕ => (n:ℝ) ≤ t*N), V (X p) n p
    let J := fun x : ℝ =>
      ∫ y in Set.Icc (max x (a x)) (min ((1-x)/2) (b x)),
        R x y / (y*(1-x-y))
    let lip := fun f : ℝ → ℝ =>
      ∀ x ∈ I, ∀ u ∈ I, |f x - f u| ≤ K * |x-u|
    (∀ p ∈ P, ∀ t ∈ I,
      |(p:ℝ) * B p t - W (X p) * max (t - (p:ℝ)^2/N) 0 / (1-X p)
        - t * J (X p)| ≤ C * (1+K) / (η^2*L)) ∧
    (lip W → lip a → lip b → (∀ y ∈ I, lip (fun x => R x y)) →
      ∀ t ∈ I,
        |(∑ p ∈ P, B p t) -
          t * (∫ x in Set.Icc η (1/2), (W x / (1-x) + J x) / x)| ≤
          C * (1+K) / (η^3*L))) := by
  exact Lay.total
