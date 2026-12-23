import Mathlib

theorem Conjectures.CenterManuscripts.PlaneIrreducibleFibre : (by
  classical
  exact ∀ (p : MvPolynomial (Fin 2) ℚ) (x : ℚ), Irreducible p → 1 < p.totalDegree → MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C x, Polynomial.X] p ≠ 0) := by
  intro p x hirr hdeg
  obtain ⟨ψ, hψ⟩ : ∃ ψ : MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 2) ℚ, ∀ p, ψ p = Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1) (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C x, Polynomial.X] p) :=
    ⟨(Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)).comp (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C x, Polynomial.X]), fun p => rfl⟩
  have hψC : ∀ a : ℚ, ψ (MvPolynomial.C a) = MvPolynomial.C a := by
    intro a
    rw [hψ]
    simp
  have hψ0 : ψ (MvPolynomial.X 0) = MvPolynomial.C x := by
    rw [hψ]
    simp
  have hψ1 : ψ (MvPolynomial.X 1) = MvPolynomial.X 1 := by
    rw [hψ]
    simp
  have key : ∀ p : MvPolynomial (Fin 2) ℚ, MvPolynomial.X 0 - MvPolynomial.C x ∣ p - ψ p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [hψC, sub_self]
      exact dvd_zero _
    | add p q hp hq =>
      rw [map_add]
      have e : p + q - (ψ p + ψ q) = (p - ψ p) + (q - ψ q) := by ring
      rw [e]
      exact dvd_add hp hq
    | mul_X p i hp =>
      rw [map_mul]
      have e : p * MvPolynomial.X i - ψ p * ψ (MvPolynomial.X i) = (p - ψ p) * MvPolynomial.X i + ψ p * (MvPolynomial.X i - ψ (MvPolynomial.X i)) := by ring
      rw [e]
      apply dvd_add (Dvd.dvd.mul_right hp _)
      apply Dvd.dvd.mul_left
      have hi : i = 0 ∨ i = 1 := by
        fin_cases i
        · left; rfl
        · right; rfl
      rcases hi with rfl | rfl
      · rw [hψ0]
      · rw [hψ1, sub_self]
        exact dvd_zero _
  have hker : MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C x, Polynomial.X] p = 0 ↔ MvPolynomial.X 0 - MvPolynomial.C x ∣ p := by
    constructor
    · intro h
      have h1 := key p
      rw [hψ, h, map_zero, sub_zero] at h1
      exact h1
    · rintro ⟨q, rfl⟩
      rw [map_mul, map_sub, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
      simp
  intro h0
  obtain ⟨q, hq⟩ := hker.mp h0
  have hlin : (MvPolynomial.X 0 - MvPolynomial.C x : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 1 := by
    have h1 := MvPolynomial.totalDegree_sub (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) (MvPolynomial.C x)
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C] at h1
    exact le_trans h1 (by norm_num)
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have h2 := hu.map (MvPolynomial.aeval (![x, 0] : Fin 2 → ℚ))
    rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h2
    simp at h2
  · obtain ⟨r, hr, hqr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    have h3 : p.totalDegree ≤ 1 := by
      rw [hq, hqr]
      have h4 := MvPolynomial.totalDegree_mul (MvPolynomial.X 0 - MvPolynomial.C x : MvPolynomial (Fin 2) ℚ) (MvPolynomial.C r)
      rw [MvPolynomial.totalDegree_C, add_zero] at h4
      exact le_trans h4 hlin
    omega
