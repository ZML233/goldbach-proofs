import Mathlib

theorem Conjectures.Bsd.PortErCompletionZeroTransfer : (by
  classical
  exact
    let lf : WeierstrassCurve ℚ → ℂ → Nat.Primes → ℂ := fun E s p =>
      letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
      (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsL : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    let Euler : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    let IsC : WeierstrassCurve ℚ → (ℂ → ℂ) → (ℂ → ℂ) → Prop := fun E L Λ =>
      IsL E L ∧ Differentiable ℂ Λ ∧
      (∃ N : ℕ, 0 < N ∧ ∀ s : ℂ, 0 < s.re →
        Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
      (∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∀ s : ℂ, Λ (2 - s) = w * Λ s)
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L Λ : ℂ → ℂ, IsC E L Λ → ∀ s : ℂ, 0 < s.re → (Λ s = 0 ↔ L s = 0)) := by
  classical
  dsimp only
  intro E hE L Lambda hLam s hs
  obtain ⟨-, -, ⟨N, hNpos, hrep⟩, -⟩ := hLam
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hNpos)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt Real.pi_pos)
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hpi
  have hpow1 : (N : ℂ) ^ (s / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hNc)
  have hpow2 : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi)
  have hfac : (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s ≠ 0 :=
    mul_ne_zero (mul_ne_zero hpow1 hpow2) (Complex.Gamma_ne_zero_of_re_pos hs)
  rw [hrep s hs]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · exact absurd h1 hfac
    · exact h2
  · intro h
    rw [h, mul_zero]
