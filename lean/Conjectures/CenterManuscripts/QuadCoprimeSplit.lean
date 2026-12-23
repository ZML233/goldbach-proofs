import Mathlib

theorem Conjectures.CenterManuscripts.QuadCoprimeSplit : (by
  classical
  exact ∀ N x y : ℕ, 0 < N → ((N ∣ Nat.lcm x y) ↔ ∃ s t : ℕ, 0<s ∧ 0<t ∧ Nat.Coprime s t ∧ s*t=N ∧ s ∣ x ∧ t ∣ y)) := by
  intro N x y hN
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos x with hx | hx
    · subst hx
      exact ⟨N, 1, hN, Nat.one_pos, Nat.coprime_one_right N, Nat.mul_one N, Nat.dvd_zero N, Nat.one_dvd y⟩
    rcases Nat.eq_zero_or_pos y with hy | hy
    · subst hy
      exact ⟨1, N, Nat.one_pos, hN, Nat.coprime_one_left N, Nat.one_mul N, Nat.one_dvd x, Nat.dvd_zero N⟩
    have hcop := Nat.coprime_factorizationLCMLeft_factorizationLCMRight x y
    have hmul := Nat.factorizationLCMLeft_mul_factorizationLCMRight (Nat.pos_iff_ne_zero.mp hx) (Nat.pos_iff_ne_zero.mp hy)
    have hl := Nat.factorizationLCMLeft_dvd_left x y
    have hr := Nat.factorizationLCMRight_dvd_right x y
    refine ⟨Nat.gcd N (Nat.factorizationLCMLeft x y), Nat.gcd N (Nat.factorizationLCMRight x y), Nat.gcd_pos_of_pos_left _ hN, Nat.gcd_pos_of_pos_left _ hN, ?_, ?_, ?_, ?_⟩
    · exact Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right _ _) hcop)
    · rw [← Nat.Coprime.gcd_mul N hcop, hmul]
      exact Nat.gcd_eq_left h
    · exact dvd_trans (Nat.gcd_dvd_right _ _) hl
    · exact dvd_trans (Nat.gcd_dvd_right _ _) hr
  · rintro ⟨s, t, hs, ht, hst, hN', hsx, hty⟩
    rw [← hN']
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hst (dvd_trans hsx (Nat.dvd_lcm_left x y)) (dvd_trans hty (Nat.dvd_lcm_right x y))
