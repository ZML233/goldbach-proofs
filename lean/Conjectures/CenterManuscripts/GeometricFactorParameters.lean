import Mathlib

open MvPolynomial
theorem Conjectures.CenterManuscripts.GeometricFactorParameters : (by
  classical
  exact let K := AlgebraicClosure ℚ; let V := Bool × (Fin 2 →₀ ℕ); let R := MvPolynomial V ℚ; let form := fun (b : Bool) (d : ℕ) => ∑ m ∈ (Finsupp.finite_of_degree_le (σ := Fin 2) d).toFinset, (MvPolynomial.monomial m (MvPolynomial.X (b,m)) : MvPolynomial (Fin 2) R); let sub := fun x : V → K => MvPolynomial.map (σ := Fin 2) (MvPolynomial.aeval x : R →ₐ[ℚ] K).toRingHom; ∀ (e f : ℕ) (g h : MvPolynomial (Fin 2) K), ((g.totalDegree ≤ e ∧ h.totalDegree ≤ f) ↔ (∃ x : V → K, sub x (form false e) = g ∧ sub x (form true f) = h))) := by
  classical
  intro K V R form sub e f g h
  have coeff (x : V → K) (b : Bool) (d : ℕ) (m : Fin 2 →₀ ℕ) :
      (sub x (form b d)).coeff m = if m.degree ≤ d then x (b,m) else 0 := by
    unfold sub form
    rw [coeff_map,coeff_sum]
    simp only [coeff_monomial,Finset.sum_ite_eq',Set.Finite.mem_toFinset,Set.mem_setOf_eq]
    split <;> simp
  have bound (x : V → K) (b : Bool) (d : ℕ) :
      (sub x (form b d)).totalDegree ≤ d := by
    apply Finset.sup_le
    intro m hm
    change m.degree ≤ d
    by_contra hn
    exact mem_support_iff.mp hm (by rw [coeff,ite_eq_right hn])
  have spec (x : V → K) (b : Bool) (d : ℕ) (q : MvPolynomial (Fin 2) K)
      (hq : q.totalDegree ≤ d) (hx : ∀ m, x (b,m) = q.coeff m) : sub x (form b d) = q := by
    ext m
    rw [coeff,hx]
    split
    · rfl
    · rename_i hn
      exact Eq.symm (not_ne_iff.mp (fun nz => hn ((le_totalDegree (mem_support_iff.mpr nz)).trans hq)))
  constructor
  · rintro ⟨hg,hh⟩
    let x : V → K := fun v => if v.1 then h.coeff v.2 else g.coeff v.2
    exact ⟨x,spec x false e g hg (fun _ => rfl),spec x true f h hh (fun _ => rfl)⟩
  · rintro ⟨x,rfl,rfl⟩
    exact ⟨bound x false e,bound x true f⟩
