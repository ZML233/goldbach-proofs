import Mathlib

theorem Conjectures.Bsd.ClosureShaHomogeneousInductionMvpolynomial : (by classical exact (∀ {σ ι R : Type*} [CommRing R] (f : ι → MvPolynomial σ R) (d : ι → ℕ),
    (∀ i, (f i).IsHomogeneous (d i)) → ∀ {m : ℕ} {p : MvPolynomial σ R},
    p.IsHomogeneous m → p ∈ Ideal.span (Set.range f) →
    ∀ {P : MvPolynomial σ R → Prop}, P 0 → (∀ p q, P p → P q → P (p + q)) →
      (∀ i n q, n + d i = m → q.IsHomogeneous n → P (q * f i)) → P p)) := by
  classical
  intro σ ι R _ f d hf m p hp hmem P hP0 hPadd hPterm
  have hmain : ∀ x ∈ Ideal.span (Set.range f),
      ∀ q : MvPolynomial σ R, P (MvPolynomial.homogeneousComponent m (q * x)) := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => ∀ q : MvPolynomial σ R,
      P (MvPolynomial.homogeneousComponent m (q * x))) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩ q
      refine MvPolynomial.induction_on' q ?_ ?_
      · intro s r
        have hmon : (MvPolynomial.monomial s r).IsHomogeneous (s.sum fun _ k => k) :=
          MvPolynomial.isHomogeneous_monomial (r := r) rfl
        have hprod : (MvPolynomial.monomial s r * f i).IsHomogeneous ((s.sum fun _ k => k) + d i) :=
          hmon.mul (hf i)
        by_cases hdeg : (s.sum fun _ k => k) + d i = m
        · rw [hdeg] at hprod
          rw [MvPolynomial.homogeneousComponent_eq_self hprod]
          exact hPterm i (s.sum fun _ k => k) (MvPolynomial.monomial s r) hdeg hmon
        · rw [MvPolynomial.homogeneousComponent_eq_zero' m _ (fun k hk => by
            intro hne
            have h1 : Finsupp.degree k = (s.sum fun _ j => j) + d i := by
              have h2 := hprod (MvPolynomial.mem_support_iff.mp hk)
              simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using h2
            exact hdeg (h1.symm.trans hne))]
          exact hP0
      · intro q₁ q₂ hq₁ hq₂
        rw [add_mul, map_add]
        exact hPadd _ _ hq₁ hq₂
    · intro q
      simp [hP0]
    · intro x₁ x₂ _ _ hx₁ hx₂ q
      rw [mul_add, map_add]
      exact hPadd _ _ (hx₁ q) (hx₂ q)
    · intro r x₁ _ hx₁ q
      rw [smul_eq_mul, ← mul_assoc]
      exact hx₁ (q * r)
  have h1 := hmain p hmem 1
  rw [one_mul, MvPolynomial.homogeneousComponent_eq_self hp] at h1
  exact h1
