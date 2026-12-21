import Mathlib

namespace GradingCounter

theorem get_equiv (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A]
    (hd : ringKrullDim A = 4) (y : Fin 5 → Polynomial A)
    (hy : ∀ i, y i = Polynomial.C ((y i).coeff 0) ∨ (y i).coeff 0 = 0)
    (hs : Algebra.adjoin ℂ (Set.range y) = ⊤) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) := by
  classical
  have hex : ∃ i, (y i).coeff 0 = 0 := by
    by_contra! h
    let c : A →ₐ[ℂ] Polynomial A := Polynomial.CAlgHom
    have hle : Algebra.adjoin ℂ (Set.range y) ≤ c.range := by
      apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      exact ⟨(y i).coeff 0, ((hy i).resolve_right (h i)).symm⟩
    rw [hs] at hle
    have hx : (Polynomial.X : Polynomial A) ∈ c.range := hle (by simp)
    obtain ⟨a,ha⟩ := hx
    change Polynomial.C a = Polynomial.X at ha
    have hc := congrArg (fun p : Polynomial A => p.coeff 1) ha
    simp at hc
  obtain ⟨i,hi⟩ := hex
  let e : Polynomial A →ₐ[ℂ] A :=
    { toRingHom := Polynomial.constantCoeff
      commutes' := fun a => by
        change (Polynomial.C (algebraMap ℂ A a)).coeff 0 = _
        simp }
  let f : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] A :=
    MvPolynomial.aeval (fun j : Fin 4 => (y (i.succAbove j)).coeff 0)
  have hle : Algebra.adjoin ℂ (Set.range y) ≤ f.range.comap e := by
    apply Algebra.adjoin_le
    rintro _ ⟨k,rfl⟩
    change (y k).coeff 0 ∈ f.range
    by_cases hki : k = i
    · rw [hki, hi]
      exact zero_mem _
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hki
    refine ⟨MvPolynomial.X j, ?_⟩
    simp [f, hj]
  rw [hs] at hle
  have hsur : Function.Surjective f := by
    intro a
    have hmem : Polynomial.C a ∈ f.range.comap e := hle (by simp)
    change (Polynomial.C a).coeff 0 ∈ f.range at hmem
    rw [Polynomial.coeff_C_zero] at hmem
    exact hmem
  have hinj : Function.Injective f := by
    intro p q hpq
    by_contra hn
    have hdim := ringKrullDim_succ_le_of_surjective f.toRingHom hsur
      (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hn))
      (show f (p-q) = 0 by rw [map_sub, hpq, sub_self])
    rw [hd, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field] at hdim
    norm_num [Nat.card_fin] at hdim
  exact ⟨(AlgEquiv.ofBijective f ⟨hinj, hsur⟩).symm⟩

end GradingCounter
