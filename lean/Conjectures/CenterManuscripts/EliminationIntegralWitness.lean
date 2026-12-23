import Mathlib

theorem Conjectures.CenterManuscripts.EliminationIntegralWitness : (by
  classical
  exact let A := MvPolynomial (Fin 2) ℚ; ∀ (p q : A), Module.Finite ℚ (A ⧸ Ideal.span ({p,q} : Set A)) → ∀ i : Fin 2, ∃ (f : Polynomial ℤ) (a b : A), f ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X i : A) f = a * p + b * q) := by
  classical
  intro A p q h i
  let I := Ideal.span ({p,q} : Set A)
  let π := Ideal.Quotient.mkₐ ℤ I
  let x := (MvPolynomial.X i : A)
  have ha : IsAlgebraic ℚ (π x) := isAlgebraic_iff_isIntegral.mpr
    (Algebra.IsIntegral.isIntegral _)
  obtain ⟨f, hf, he⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ (A ⧸ I)).mpr ha
  rw [Polynomial.aeval_algHom_apply] at he
  have hmem : Polynomial.aeval x f ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp he
  obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp hmem
  exact ⟨f,a,b,hf,hab.symm⟩
