import Mathlib

theorem Conjectures.CenterManuscripts.EliminationStripZero : (by
  classical
  exact ∀ f : Polynomial ℤ, f ≠ 0 → ∃ g : Polynomial ℤ, f = Polynomial.X ^ f.natTrailingDegree * g ∧ g.coeff 0 = f.trailingCoeff ∧ g.coeff 0 ≠ 0 ∧ ∀ x : ℚ, x ≠ 0 → Polynomial.aeval x f = 0 → Polynomial.aeval x g = 0) := by
  intro f hf
  have h : Polynomial.X ^ f.natTrailingDegree ∣ f :=
    Polynomial.X_pow_dvd_iff.mpr (fun _ he => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree he)
  obtain ⟨g,hg⟩ := h
  have hc : g.coeff 0 = f.trailingCoeff := by
    calc
      _ = (Polynomial.X ^ f.natTrailingDegree * g).coeff (0 + f.natTrailingDegree) := (Polynomial.coeff_X_pow_mul _ _ _).symm
      _ = f.coeff f.natTrailingDegree := by rw [← hg,zero_add]
      _ = _ := rfl
  refine ⟨g,hg,hc,by rw [hc]; exact Polynomial.trailingCoeff_ne_zero.mpr hf,?_⟩
  intro x hx he
  have ht := congrArg (Polynomial.aeval x) hg
  rw [he,map_mul,map_pow,Polynomial.aeval_X] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (pow_ne_zero _ hx)
