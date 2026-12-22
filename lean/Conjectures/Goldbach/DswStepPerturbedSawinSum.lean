import Conjectures.Goldbach.DswStepPerturbedSawinSum.Complete

theorem Conjectures.Goldbach.DswStepPerturbedSawinSum : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K) ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val)
    let U := fun n : ℕ => (Finset.range (n+1)).biUnion M
    let mu := fun F : Polynomial K => if Squarefree F then
      (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card else 0
    let G := fun (d : ℕ) (Y : Polynomial K) => ∑ J ∈ (M d).filter (fun J => J ∣ Y), mu (Y / J)
    let phi := fun g : Polynomial K => ((M g.natDegree).filter (fun Y => IsCoprime Y g)).card
    let mean := fun (n d : ℕ) (g : Polynomial K) =>
      (∑ Y ∈ (M n).filter (fun Y => IsCoprime Y g), G d Y) / (phi g : ℝ)
    let prog := fun (n d : ℕ) (g a : Polynomial K) =>
      ∑ Y ∈ (M n).filter (fun Y => g ∣ Y - a), G d Y
    q = 625 → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ u v : ℝ, 1/3 ≤ u → u ≤ v → v ≤ 4*u-1 → 5*v+2*u ≤ 3 → 1 ≤ 5*v-3*u →
    ∀ r d m : ℕ, 2 ≤ m → m ≤ r → d < m →
    |(r : ℝ) - n| ≤ δ*n → |(d : ℝ) - u*n| ≤ δ*n → |(m : ℝ) - (1-v)*n| ≤ δ*n →
    ∀ g ∈ M m, Squarefree g → ∀ a : Polynomial K, IsCoprime a g →
      |prog r d g a| ≤ q^(r-m) * Real.exp (-(n : ℝ)/100)) := by
  exact Fruit.solved.2.2
