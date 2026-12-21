import Conjectures.TwinPrimes.F3bgcTwoSidedCofactorDeletion.Deletion

/-
SPDX-License-Identifier: Apache-2.0
Two-sided deletion of cofactors in characteristic three. The long factors
are treated by reciprocal completion and a fourth moment over primitive
residues, reflected using complementary polynomial divisors.
-/

theorem Conjectures.TwinPrimes.F3bgcTwoSidedCofactorDeletion : (by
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
  (∀ η : ℝ, 0 < η → η < (1 : ℝ) / 10 →
    ∃ ρ c_decay C₀ : ℝ, 0 < ρ ∧ 0 < c_decay ∧ 0 < C₀ ∧ ∃ n₀ : ℕ,
      ∀ (n u v : ℕ) (lam₀ : ZMod 3) (h D E : Polynomial (ZMod 3)),
        n₀ ≤ n → lam₀ ≠ 0 →
        ((lam₀ = 1 ∧ h ≠ 0 ∧ h.natDegree < n) ∨ (lam₀ = -1 ∧ h.natDegree ≤ n ∧ h.coeff n = 2)) →
        let T₀ : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 6));
        let Kcut : ℕ := n / 2 - 2 * T₀;
        Kcut < u → u < n - T₀ → Kcut < v → v < n - T₀ →
        (((8 * min u v + 7 * max u v : ℕ) : ℝ) ≤ (8 - η) * (n : ℝ) ∨
         (((2 * min u v + 5 * max u v : ℕ) : ℝ) ≤ (4 - η) * (n : ℝ) ∧
          ((min ((19 * min u v + 16 * max u v : ℤ) - 19 * (n : ℤ)) ((11 * min u v + 4 * max u v : ℤ) - 8 * (n : ℤ)) : ℝ) ≤ -η * (n : ℝ)))) →
        D.Monic → E.Monic → ((D.natDegree + E.natDegree : ℕ) : ℝ) ≤ ρ * (n : ℝ) →
        IsCoprime D E → IsCoprime (D * E) h →
        let N_P : Polynomial (ZMod 3) → ℕ := fun P =>
          (@Finset.filter (Polynomial (ZMod 3) × Polynomial (ZMod 3) × Polynomial (ZMod 3))
            (fun RqS => RqS.2.1 ∈ primeSet3 u ∧ D ∣ RqS.1 ∧ E ∣ RqS.2.2 ∧ IsCoprime (P * RqS.1) h ∧
              RqS.2.1 * RqS.2.2 = Polynomial.C lam₀ * (P * RqS.1) + h)
            (Classical.decPred _) (monicSet3 (n - v) ×ˢ (primeSet3 u ×ˢ monicSet3 (n - u)))).card;
        let phiH : ℝ := ((@Finset.filter (Polynomial (ZMod 3)) (fun x => IsCoprime x h) (Classical.decPred _) (vecSet3 h.natDegree)).card : ℝ);
        (((v : ℝ) / (3 : ℝ) ^ v) * ∑ P ∈ (@Finset.filter (Polynomial (ZMod 3)) (fun P => ¬(P ∣ h)) (Classical.decPred _) (primeSet3 v)),
          |((u : ℝ) * (N_P P : ℝ)) / (3 : ℝ) ^ (n - v) - (phiH / ((3 : ℝ) ^ h.natDegree * (3 : ℝ) ^ (D.natDegree + E.natDegree)))|) ≤
          C₀ * (3 : ℝ) ^ (-c_decay * (n : ℝ)))
)) := by
  classical
  intro poly₃ monic₃ mons₃ vecs₃ primes₃ mu₃ lam₃ von₃ η hη _
  obtain ⟨ρ,n₀,hρ,hr⟩ := Cofactor.parameters hη
  refine ⟨ρ,ρ,1,hρ,hρ,one_pos,n₀,?_⟩
  intro n u v l h D E hn hl hc T K hu _ hv _ hg hd he hde hd' hh
  obtain ⟨s,hs,h₁,h₂,h₃,h₄⟩ := hr n hn
  exact Cofactor.deletion hs h₁ h₂ h₃ h₄ hl hc hu hv hg hd he hde hd' hh
