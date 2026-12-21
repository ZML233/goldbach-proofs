import Conjectures.TwinPrimes.F3bgcSignedSieveAndGoldbachApprox.Repay

/-
SPDX-License-Identifier: Apache-2.0
Signed sieve with marked factors for shifted primes over the ternary field.
Following Du, Wang and Shen, 2612.02854, §§3–4. The finite sieve profiles
are enclosed by rational coefficient tables and elementary recurrences.
-/

theorem Conjectures.TwinPrimes.F3bgcSignedSieveAndGoldbachApprox : (by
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
  (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (n : ℕ) (lam₀ : ZMod 3) (h : Polynomial (ZMod 3)),
    n₀ ≤ n → lam₀ ≠ 0 →
    ((lam₀ = 1 ∧ h ≠ 0 ∧ h.natDegree < n) ∨ (lam₀ = -1 ∧ h.natDegree ≤ n ∧ h.coeff n = 2)) →
    ∃ S_h : ℝ, Filter.Tendsto (fun M : ℕ => ∏ d ∈ Finset.Icc 1 M, ∏ p ∈ primeSet3 d,
      let pf : ℝ := (3 : ℝ) ^ p.natDegree;
      (1 - (if ¬(p ∣ h) then (1 : ℝ) / (pf - 1) else 0)) / (1 - 1 / pf)) Filter.atTop (nhds S_h) ∧
    let Xh : ℝ := (((primeSet3 n).card : ℝ) / (n : ℝ)) * S_h;
    let countOmega : Finset ℕ → ℕ := fun S =>
      (@Finset.filter (Polynomial (ZMod 3)) (fun P =>
        let G := Polynomial.C lam₀ * P + h;
        Squarefree G ∧ (UniqueFactorizationMonoid.normalizedFactors G).card ∈ S ∧
        ∀ q : Polynomial (ZMod 3), q.Monic → Irreducible q → q ∣ G → (n : ℝ) / 17 < (q.natDegree : ℝ))
        (Classical.decPred _) (primeSet3 n)).card;
    (((countOmega {1, 3} : ℝ) ≥ ((0.0168 : ℝ) - ε) * Xh) ∧
     ((countOmega {2, 4} : ℝ) ≥ ((1.813 : ℝ) - ε) * Xh)))
)) := by
  classical
  intro poly₃ monic₃ mons₃ vecs₃ primes₃ mu₃ lam₃ von₃ ε hε
  have hp : primes₃ = Paired.primes := Paired.entry_eq
  rw [hp]
  obtain ⟨N,hN⟩ := Paired.eventual_plan
  refine ⟨N,?_⟩
  intro n lam a hn _ hc
  obtain ⟨p,A,D,B,R⟩ := hN n hn
  obtain ⟨H,ha⟩ := Paired.shifts hc
  obtain ⟨σ,ht,hs,hk⟩ := Paired.Reference.singular_limit H.2.1 ha
  exact ⟨σ,ht,R.finish H hs hk hε true,R.finish H hs hk hε false⟩
