import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.AnfwHighslopeCoupledOneFiveModThreeLock : (by
  classical
  exact
    (∀ n p₁ p₂ q : ℕ, p₁.Prime → p₂.Prime → q.Prime →
      5 ≤ p₁ → 5 ≤ p₂ → 5 ≤ q →
      p₁ + q = 2 * n → p₂ + 5 * q = 2 * n → 3 ∣ n) ∧
    (∀ k n p q : ℕ, k.Prime → 13 ≤ k → p.Prime → q.Prime →
      k ∣ n → p + k * q = 2 * n → p = k)) := by
  constructor
  · intro n p₁ p₂ q hp₁ hp₂ hq hl₁ hl₂ hlq he₁ he₂
    have nonzero (p : ℕ) (hp : p.Prime) (hl : 5 ≤ p) : ¬ 3 ∣ p := by
      intro h
      have := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp h
      omega
    have h₁ := nonzero p₁ hp₁ hl₁
    have h₂ := nonzero p₂ hp₂ hl₂
    have h₃ := nonzero q hq hlq
    rcases (show p₁ % 3 = 1 ∨ p₁ % 3 = 2 by omega) with ha | ha <;>
      rcases (show p₂ % 3 = 1 ∨ p₂ % 3 = 2 by omega) with hb | hb <;>
      rcases (show q % 3 = 1 ∨ q % 3 = 2 by omega) with hc | hc <;> omega
  · intro k n p q hk _ hp _ hkn he
    have hsum : k ∣ p + k * q := he.symm ▸ dvd_mul_of_dvd_right hkn 2
    have hkp : k ∣ p := (Nat.dvd_add_left (dvd_mul_right k q)).mp hsum
    exact ((Nat.prime_dvd_prime_iff_eq hk hp).mp hkp).symm
