import Conjectures.TwinPrimes.F3bgcFlatSliceTypeOneAndPnt.Rates

/-
SPDX-License-Identifier: Apache-2.0
Flat-slice Type I estimates and the prime number theorem over the field
of three elements. See Du, Wang and Shen, arXiv 2612.02854, §§5–6.
-/

theorem Conjectures.TwinPrimes.F3bgcFlatSliceTypeOneAndPnt : (by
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
  (∀ (η : ℝ) (isLam : Bool), 0 < η → η < (2 : ℝ) / 3 →
    let f : Polynomial (ZMod 3) → ℝ := fun G => if isLam then lam3 G else mu3 G;
    ∃ (c_η c_p C₀ : ℝ) (n₀ : ℕ), 0 < c_η ∧ 0 < c_p ∧ 0 < C₀ ∧
      ∀ (n D : ℕ) (b : Polynomial (ZMod 3) → Polynomial (ZMod 3)),
        n₀ ≤ n → (n % 3 = 0 ∨ n % 3 = 1) → (D : ℝ) ≤ ((2 : ℝ) / 3 - η) * (n : ℝ) →
        let F_n : Finset (Polynomial (ZMod 3)) := @Finset.filter (Polynomial (ZMod 3))
          (fun G => ∀ i : ℕ, i % 3 = 2 → G.coeff i = 0) (Classical.decPred _) (monicSet3 n);
        let s_n : ℕ := if n % 3 = 0 then 2 * (n / 3) else 2 * (n / 3) + 1;
        (∑ d ∈ monicSet3 D, |∑ G ∈ (@Finset.filter (Polynomial (ZMod 3)) (fun G => d ∣ (G - b d)) (Classical.decPred _) F_n), f G|) ≤
          C₀ * (3 : ℝ) ^ ((s_n : ℝ) - c_η * (n : ℝ)) ∧
        (∑ d ∈ (@Finset.filter (Polynomial (ZMod 3)) (fun d => Squarefree d) (Classical.decPred _) (monicSet3 D)),
          |(((@Finset.filter (Polynomial (ZMod 3)) (fun G => d ∣ (G - b d)) (Classical.decPred _) F_n).card : ℝ) - (3 : ℝ) ^ ((s_n : ℤ) - (D : ℤ)))|) ≤
          C₀ * (3 : ℝ) ^ ((s_n : ℝ) - c_η * (n : ℝ)) ∧
        |((@Finset.filter (Polynomial (ZMod 3)) (fun G => Irreducible G) (Classical.decPred _) F_n).card : ℝ) - (3 : ℝ) ^ s_n / (n : ℝ)| ≤
          C₀ * ((3 : ℝ) ^ s_n / (n : ℝ)) * (3 : ℝ) ^ (-c_p * (n : ℝ)))
)) := by
  classical
  exact fun η t hη _ => FlatThree.result η t hη
