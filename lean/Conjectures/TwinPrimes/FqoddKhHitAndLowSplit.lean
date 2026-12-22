import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part46StackBound

-- SPDX-License-Identifier: Apache-2.0
-- From quietsmile's verified FqoddBilinearFactorOperatorMain proof.
-- Part13Goals supplies the split formulation. Part46StackBound proves
-- both estimates together. Keep the original dictionary verbatim here.

private abbrev khSplitStatement : Prop := (by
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
  (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (c_bnd ε A : ℝ) (isLam : Bool),
    3 ≤ ringChar K → 0 < c_bnd → c_bnd < (1 : ℝ) / 4 → 0 < ε → 1 ≤ A →
    let q : ℕ := Fintype.card K;
    let f : Polynomial K → ℝ := fun F => if isLam then fLam K F else fMu K F;
    ∃ (C_K C_hit C_low : ℝ) (n₀ : ℕ), 0 < C_K ∧ 0 < C_hit ∧ 0 < C_low ∧
      ∀ (n a : ℕ) (lam₀ : K) (h : Polynomial K),
        n₀ ≤ n → c_bnd * (n : ℝ) ≤ (a : ℝ) → (a : ℝ) ≤ ((1 : ℝ) / 2 - c_bnd) * (n : ℝ) → lam₀ ≠ 0 →
        ((lam₀ = 1 ∧ h ≠ 0 ∧ h.natDegree < n) ∨ (lam₀ ≠ 1 ∧ h.natDegree ≤ n ∧ h.coeff n = 1 - lam₀)) →
        let b := n - a;
        ∃ (hitPred : Polynomial K → Polynomial K → Prop),
          (∀ (u : Polynomial K → ℂ) (v : Polynomial K → ℂ),
            ‖∑ A₁ ∈ monicFinset K a, ∑ B₁ ∈ monicFinset K b,
              if hitPred A₁ B₁ then star (u A₁) * (f (Polynomial.C lam₀ * (A₁ * B₁) + h) : ℂ) * v B₁ else 0‖
            ≤ C_hit * (q : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ (-A) *
              Real.sqrt (∑ A₁ ∈ monicFinset K a, ‖u A₁‖ ^ 2) * Real.sqrt (∑ B₁ ∈ monicFinset K b, ‖v B₁‖ ^ 2)) ∧
          (∀ (u : Polynomial K → ℂ) (v : Polynomial K → ℂ),
            ‖∑ A₁ ∈ monicFinset K a, ∑ B₁ ∈ monicFinset K b,
              if ¬hitPred A₁ B₁ then star (u A₁) * (f (Polynomial.C lam₀ * (A₁ * B₁) + h) : ℂ) * v B₁ else 0‖
            ≤ C_low * (q : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2 + ε) *
              Real.sqrt (∑ A₁ ∈ monicFinset K a, ‖u A₁‖ ^ 2) * Real.sqrt (∑ B₁ ∈ monicFinset K b, ‖v B₁‖ ^ 2)) ∧
          (∑ A₁ ∈ monicFinset K a, ∑ A₂ ∈ monicFinset K a,
            |∑ B₁ ∈ monicFinset K b, (if ¬hitPred A₁ B₁ then f (Polynomial.C lam₀ * (A₁ * B₁) + h) else 0) *
              (if ¬hitPred A₂ B₁ then f (Polynomial.C lam₀ * (A₂ * B₁) + h) else 0)| ^ 2
            ≤ C_low * (q : ℝ) ^ (2 * n) * (n : ℝ) ^ (-2 + ε)))
))

theorem Conjectures.TwinPrimes.FqoddKhHitAndLowSplit : khSplitStatement := by
  exact ShiftFactor.both_goals.2
