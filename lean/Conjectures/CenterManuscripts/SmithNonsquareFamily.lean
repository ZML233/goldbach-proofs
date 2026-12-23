import Mathlib

theorem Conjectures.CenterManuscripts.SmithNonsquareFamily : (by
  classical
  exact ∀ x : ℕ, 0<x → (∀ p : ℕ, p.Prime → p ∣ 27*x^2 → p^2 ∣ 27*x^2) ∧ ¬ IsSquare (27*x^2)) := by
  intro x hx
  constructor
  · intro p hp hp_dvd
    have hp3x : p ∣ 3 ∨ p ∣ x := by
      have hp' : Prime p := hp.prime
      have h1 : p ∣ (3:ℕ)^3 * x^2 := by simpa [show (27:ℕ) = 3^3 by norm_num, mul_comm, mul_left_comm] using hp_dvd
      rcases hp'.dvd_mul.mp h1 with hA | hB
      · left; exact hp'.dvd_of_dvd_pow hA
      · right; exact hp'.dvd_of_dvd_pow hB
    rcases hp3x with h3 | hxd
    · have hp_eq : p = 3 := by
        rcases (Nat.dvd_prime Nat.prime_three).mp h3 with h1 | h3eq
        · exact absurd h1 hp.ne_one
        · exact h3eq
      subst hp_eq
      exact ⟨3 * x^2, by ring⟩
    · obtain ⟨c, hc⟩ := hxd
      exact ⟨27 * c^2, by rw [hc]; ring⟩
  · intro hsq
    rw [Nat.isSquare_iff_even_factorization] at hsq
    have hf := hsq 3 Nat.prime_three
    have hx0 : x ≠ 0 := ne_of_gt hx
    have h27fac : ((3:ℕ)^3).factorization 3 = 3 := by
      rw [Nat.factorization_pow, Nat.prime_three.factorization]
      simp [smul_eq_mul]
    have hx2fac : (x^2).factorization 3 = 2 * x.factorization 3 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply]
      rfl
    have h27x : (27 * x^2).factorization 3 = 3 + 2 * x.factorization 3 := by
      rw [show (27:ℕ) = 3^3 by norm_num, Nat.factorization_mul (by norm_num) (pow_ne_zero 2 hx0), Finsupp.add_apply, h27fac, hx2fac]
    rw [h27x] at hf
    rw [Nat.even_iff] at hf
    omega
