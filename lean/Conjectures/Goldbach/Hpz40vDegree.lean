import Mathlib
import ResearchSupport.Defs

theorem Conjectures.Goldbach.Hpz40vDegree : by
  classical
  exact
    ∀ (M : Finset ℕ) (p : Polynomial ℚ), (∀ m ∈ M, 0 < m) →
      p ≠ 0 → (∀ m ∈ M, (Polynomial.X^m - 1) ∣ p) →
      (∑ d ∈ M.biUnion Nat.divisors, Nat.totient d) ≤ p.natDegree := by
  classical
  intro M p hM hp hdiv
  let D := M.biUnion Nat.divisors
  have hdvd : ∀ d ∈ D, Polynomial.cyclotomic d ℚ ∣ p := by
    intro d hd
    obtain ⟨m, hm, hdm⟩ := Finset.mem_biUnion.mp hd
    have hc : Polynomial.cyclotomic d ℚ ∣
        ∏ i ∈ m.divisors, Polynomial.cyclotomic i ℚ :=
      Finset.dvd_prod_of_mem (fun i => Polynomial.cyclotomic i ℚ) hdm
    rw [Polynomial.prod_cyclotomic_eq_X_pow_sub_one (hM m hm) ℚ] at hc
    exact hc.trans (hdiv m hm)
  have hprod : (∏ d ∈ D, Polynomial.cyclotomic d ℚ) ∣ p := by
    apply Finset.prod_dvd_of_coprime _ hdvd
    intro i hi j hj hij
    exact Polynomial.cyclotomic.isCoprime_rat hij
  have hdeg := Polynomial.natDegree_le_of_dvd hprod hp
  rw [Polynomial.natDegree_prod_of_monic D (fun d => Polynomial.cyclotomic d ℚ)
    (fun d hd => Polynomial.cyclotomic.monic d ℚ)] at hdeg
  simpa only [Polynomial.natDegree_cyclotomic] using hdeg
