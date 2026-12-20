import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.AnfwDualformCoprimeSlopeDivisibilityPin : (by
  classical
  exact
    (∀ a b m p q : ℕ, b.Prime → p.Prime → q.Prime → a.Coprime b →
      b ∣ m → a * p + b * q = m → p = b) ∧
    (∀ a b m p q : ℕ, a.Prime → b.Prime → p.Prime → q.Prime → a.Coprime b →
      a * b ∣ m → a * p + b * q = m → p = b ∧ q = a ∧ m = 2 * a * b)) := by
  have h1 : ∀ a b m p q : ℕ, b.Prime → p.Prime → q.Prime → a.Coprime b →
      b ∣ m → a * p + b * q = m → p = b := by
    intro a b m p q hb hp _hq hcop hbm hEq
    rw [← hEq] at hbm
    have hbap : b ∣ a * p := (Nat.dvd_add_left (dvd_mul_right b q)).mp hbm
    have hbp : b ∣ p := hcop.symm.dvd_of_dvd_mul_left hbap
    rcases hp.eq_one_or_self_of_dvd b hbp with h1 | h2
    · exact absurd h1 hb.ne_one
    · exact h2.symm
  refine ⟨h1, ?_⟩
  intro a b m p q ha hb hp hq hcop habm hEq
  have hbm : b ∣ m := dvd_of_mul_left_dvd habm
  have ham : a ∣ m := dvd_of_mul_right_dvd habm
  have hp_eq : p = b := h1 a b m p q hb hp hq hcop hbm hEq
  have hq_eq : q = a := h1 b a m q p ha hq hp hcop.symm ham (by rw [add_comm]; exact hEq)
  refine ⟨hp_eq, hq_eq, ?_⟩
  rw [← hEq, hp_eq, hq_eq, mul_comm b a, ← two_mul, ← mul_assoc]
