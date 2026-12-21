import Conjectures.TwinPrimes.F3bgcFlatSliceShiftedPrimes.Peel

/-
SPDX-License-Identifier: Apache-2.0
Shifted primes in the flat slice over the field of three elements.
Following Du, Wang and Shen, arXiv 2612.02854, §§6.3–6.4.
-/

theorem Conjectures.TwinPrimes.F3bgcFlatSliceShiftedPrimes : (by
  classical
  exact (
  let poly3 : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monic3 : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => Polynomial.X ^ k + poly3 k c;
  let monicSet3 : ℕ → Finset (Polynomial (ZMod 3)) := fun d =>
    @Finset.image (Fin d → ZMod 3) (Polynomial (ZMod 3)) (Classical.decEq _) (monic3 d) Finset.univ;
  let vecSet3 : ℕ → Finset (Polynomial (ZMod 3)) := fun d =>
    @Finset.image (Fin d → ZMod 3) (Polynomial (ZMod 3)) (Classical.decEq _) (poly3 d) Finset.univ;
  let primeSet3 : ℕ → Finset (Polynomial (ZMod 3)) := fun d =>
    @Finset.filter (Polynomial (ZMod 3)) (fun P => Irreducible P) (Classical.decPred _) (monicSet3 d);
  let mu3 : Polynomial (ZMod 3) → ℝ := fun F =>
    if ¬F.Monic then 0 else if ¬Squarefree F then 0
    else if (UniqueFactorizationMonoid.normalizedFactors F).card % 2 = 0 then 1 else -1;
  let lam3 : Polynomial (ZMod 3) → ℝ := fun F =>
    if ¬F.Monic then 0 else if (UniqueFactorizationMonoid.normalizedFactors F).card % 2 = 0 then 1 else -1;
  let vonM3 : Polynomial (ZMod 3) → ℝ := fun F =>
    if ¬F.Monic ∨ F.natDegree = 0 then 0 else
      let fac := (UniqueFactorizationMonoid.normalizedFactors F).toFinset;
      if fac.card = 1 then ((∑ p ∈ fac, p.natDegree : ℕ) : ℝ) else 0;
  (∀ (ε : ℝ) (isLam : Bool), 0 < ε →
    let f : Polynomial (ZMod 3) → ℝ := fun G => if isLam then lam3 G else mu3 G;
    ∃ n₀ : ℕ, ∀ (n : ℕ) (lam₀ : ZMod 3) (h : Polynomial (ZMod 3)),
      n₀ ≤ n → (n % 3 = 0 ∨ n % 3 = 1) → lam₀ ≠ 0 →
      ((lam₀ = 1 ∧ h ≠ 0 ∧ h.natDegree < n) ∨ (lam₀ = -1 ∧ h.natDegree ≤ n ∧ h.coeff n = 2)) →
      (∀ i : ℕ, i % 3 = 2 → h.coeff i = 0) →
      let F_n : Finset (Polynomial (ZMod 3)) := @Finset.filter (Polynomial (ZMod 3))
        (fun G => ∀ i : ℕ, i % 3 = 2 → G.coeff i = 0) (Classical.decPred _) (monicSet3 n);
      let s_n : ℕ := if n % 3 = 0 then 2 * (n / 3) else 2 * (n / 3) + 1;
      |∑ P ∈ (@Finset.filter (Polynomial (ZMod 3)) (fun P => Irreducible P) (Classical.decPred _) F_n),
        f (Polynomial.C lam₀ * P + h)| ≤ ε * ((3 : ℝ) ^ s_n / (n : ℝ))) ∧
  (∀ (η : ℝ), 0 < η → η < (1 : ℝ) / 10 → ∃ (ν c_η C₀ : ℝ), 0 < ν ∧ 0 < c_η ∧ 0 < C₀ ∧ ∃ n₀ : ℕ,
    ∀ (n l D : ℕ) (lam₀ : ZMod 3) (h C : Polynomial (ZMod 3)),
      n₀ ≤ n → (n % 3 = 0 ∨ n % 3 = 1) → lam₀ ≠ 0 →
      ((lam₀ = 1 ∧ h ≠ 0 ∧ h.natDegree < n) ∨ (lam₀ = -1 ∧ h.natDegree ≤ n ∧ h.coeff n = 2)) →
      (∀ i : ℕ, i % 3 = 2 → h.coeff i = 0) →
      C.Monic → C.natDegree = l → IsCoprime C h → (l : ℝ) ≤ ν * (n : ℝ) → 3 * l < n →
      (D : ℝ) ≤ (n : ℝ) / 3 - η * (n : ℝ) →
      let F_sub : Finset (Polynomial (ZMod 3)) := @Finset.filter (Polynomial (ZMod 3))
        (fun F => ∀ i : ℕ, i % 3 = 2 → F.coeff i = 0) (Classical.decPred _) (monicSet3 (n - 3 * l));
      let s_n : ℕ := if n % 3 = 0 then 2 * (n / 3) else 2 * (n / 3) + 1;
      ∑ d ∈ (@Finset.filter (Polynomial (ZMod 3)) (fun d => Squarefree d) (Classical.decPred _) (monicSet3 D)),
        |∑ F ∈ (@Finset.filter (Polynomial (ZMod 3)) (fun F => d ∣ (Polynomial.C lam₀ * (C ^ 3 * F - h))) (Classical.decPred _) F_sub),
          mu3 F * mu3 (Polynomial.C lam₀ * (C ^ 3 * F - h))| ≤ C₀ * (3 : ℝ) ^ ((s_n : ℝ) - 2 * (l : ℝ) - c_η * (n : ℝ)))
)) := by
  classical
  exact ⟨SliceShift.shifted_result, SliceShift.double_result⟩
