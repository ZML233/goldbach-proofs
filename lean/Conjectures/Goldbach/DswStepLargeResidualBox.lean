import Conjectures.Goldbach.DswStepPerturbedSawinSum.Complete

theorem Conjectures.Goldbach.DswStepLargeResidualBox : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K) ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val)
    let U := fun n : ℕ => (Finset.range (n+1)).biUnion M
    let mu := fun F : Polynomial K => if Squarefree F then
      (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card else 0
    let G := fun (d : ℕ) (Y : Polynomial K) => ∑ J ∈ (M d).filter (fun J => J ∣ Y), mu (Y / J)
    5 ≤ ringChar K → 1087 ≤ q →
    ∀ u U₁ v W : ℝ, 1/3 ≤ u → u < U₁ → U₁ < v → v < W →
      W ≤ 4*u-1 → 5*W+2*U₁ ≤ 3 → 3/8 ≤ v →
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a : K, a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
    (h - Polynomial.C (1-a) * Polynomial.X ^ n).natDegree < n →
    let y := ⌊κ*n⌋₊
    let primes := (U y).filter Irreducible
    let V := ∏ P ∈ primes, (1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree)
    let Z := fun (l r : ℝ) (F : Polynomial K) =>
      ∑ d ∈ (Finset.range (n+1)).filter (fun (d : ℕ) => l*n ≤ (d : ℝ) ∧ (d : ℝ) ≤ r*n), G d F
    |∑ F ∈ M n,
      let Y := Polynomial.C a * F + h
      if Squarefree (F*Y) ∧ (∀ P ∈ primes, ¬ P ∣ F*Y) then Z v W F * Z u U₁ Y else 0| ≤
      ε * q^n * ((y : ℝ)+1)^2 * V / (n : ℝ)^2) := by
  exact Fruit.solved.1
