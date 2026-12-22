import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part46StackBound
-- SPDX-License-Identifier: Apache-2.0

theorem Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain : (by
  classical
  exact (
  let monicOf : ∀ (K : Type) [Field K] (d : ℕ), (Fin d → K) → Polynomial K :=
    fun _ _ d c => Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let polyVec : ∀ (K : Type) [Field K] (d : ℕ), (Fin d → K) → Polynomial K :=
    fun _ _ d c => ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicFinset : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ), Finset (Polynomial K) :=
    fun K _ _ _ d => @Finset.image (Fin d → K) (Polynomial K) (Classical.decEq _) (monicOf K d) Finset.univ;
  let vecFinset : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ), Finset (Polynomial K) :=
    fun K _ _ _ d => @Finset.image (Fin d → K) (Polynomial K) (Classical.decEq _) (polyVec K d) Finset.univ;
  let primeFinset : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ), Finset (Polynomial K) :=
    fun K _ _ _ d => @Finset.filter (Polynomial K) (fun P => Irreducible P) (Classical.decPred _) (monicFinset K d);
  let isHayesChar : ∀ (K : Type) [Field K], Polynomial K → ℕ → (Polynomial K → ℂ) → Prop :=
    fun K _ D l chi => chi 1 = 1 ∧
      (∀ A B : Polynomial K, A.Monic → B.Monic → chi (A * B) = chi A * chi B) ∧
      (∀ A : Polynomial K, A.Monic → ¬IsCoprime A D → chi A = 0) ∧
      (∀ A : Polynomial K, A.Monic → IsCoprime A D → ‖chi A‖ = 1) ∧
      (∀ A B : Polynomial K, A.Monic → B.Monic → D ∣ (A - B) →
        (∀ i : ℕ, i ≤ l → A.reverse.coeff i = B.reverse.coeff i) → chi A = chi B);
  let fMu : ∀ (K : Type) [Field K] [DecidableEq K], Polynomial K → ℝ := fun _ _ _ F =>
    if ¬F.Monic then 0 else if ¬Squarefree F then 0
    else if (UniqueFactorizationMonoid.normalizedFactors F).card % 2 = 0 then 1 else -1;
  let fLam : ∀ (K : Type) [Field K] [DecidableEq K], Polynomial K → ℝ := fun _ _ _ F =>
    if ¬F.Monic then 0 else if (UniqueFactorizationMonoid.normalizedFactors F).card % 2 = 0 then 1 else -1;
  (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (c_bnd ε : ℝ) (isLam : Bool),
    3 ≤ ringChar K → 0 < c_bnd → c_bnd < (1 : ℝ) / 4 → 0 < ε →
    let q : ℕ := Fintype.card K;
    let f : Polynomial K → ℝ := fun F => if isLam then fLam K F else fMu K F;
    ∃ C₀ > (0 : ℝ), ∃ n₀ : ℕ, ∀ (n a : ℕ) (lam₀ : K) (h : Polynomial K),
      n₀ ≤ n → c_bnd * (n : ℝ) ≤ (a : ℝ) → (a : ℝ) ≤ ((1 : ℝ) / 2 - c_bnd) * (n : ℝ) → lam₀ ≠ 0 →
      ((lam₀ = 1 ∧ h ≠ 0 ∧ h.natDegree < n) ∨ (lam₀ ≠ 1 ∧ h.natDegree ≤ n ∧ h.coeff n = 1 - lam₀)) →
      let b := n - a;
      (∀ (u : Polynomial K → ℂ) (v : Polynomial K → ℂ),
        ‖∑ A₁ ∈ monicFinset K a, ∑ B₁ ∈ monicFinset K b, star (u A₁) * (f (Polynomial.C lam₀ * (A₁ * B₁) + h) : ℂ) * v B₁‖
          ≤ C₀ * (q : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2 + ε) *
            Real.sqrt (∑ A₁ ∈ monicFinset K a, ‖u A₁‖ ^ 2) * Real.sqrt (∑ B₁ ∈ monicFinset K b, ‖v B₁‖ ^ 2)) ∧
      ((∑ A₁ ∈ monicFinset K a, ∑ A₂ ∈ (@Finset.filter (Polynomial K) (fun A₂ => A₂ ≠ A₁) (Classical.decPred _) (monicFinset K a)),
          (∑ B₁ ∈ monicFinset K b, f (Polynomial.C lam₀ * (A₁ * B₁) + h) * f (Polynomial.C lam₀ * (A₂ * B₁) + h)) ^ 2)
        ≤ C₀ * (q : ℝ) ^ (2 * n) * (n : ℝ) ^ (-2 + ε)))
)) := by
  exact ShiftFactor.both_goals.1
