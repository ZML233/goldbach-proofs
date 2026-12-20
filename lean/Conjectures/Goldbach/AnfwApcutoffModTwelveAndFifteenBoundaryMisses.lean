import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.AnfwApcutoffModTwelveAndFifteenBoundaryMisses : (by
  classical
  exact
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 12 = 1 ∧ q % 12 = 1 ∧ p + q = 62) ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 12 = 11 ∧ q % 12 = 11 ∧ p + q = 10) ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 15 = 1 ∧ q % 15 = 4 ∧ p + q = 20)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, q, hp, hq, hpr, hqr, hsum⟩
    have classify : ∀ n : ℕ, n.Prime → n % 12 = 1 → n ≤ 60 → n = 13 ∨ n = 37 := by
      intro n hn hr hb
      have hmin := hn.two_le
      have h25 : n ≠ 25 := by rintro rfl; exact (by decide : ¬ Nat.Prime 25) hn
      have h49 : n ≠ 49 := by rintro rfl; exact (by decide : ¬ Nat.Prime 49) hn
      omega
    have hpmin := hp.two_le
    have hqmin := hq.two_le
    have hp_cases := classify p hp hpr (by omega)
    have hq_cases := classify q hq hqr (by omega)
    omega
  · rintro ⟨p, q, hp, hq, hpr, hqr, hsum⟩
    omega
  · rintro ⟨p, q, hp, hq, hpr, hqr, hsum⟩
    have hmin := hp.two_le
    have : p = 16 := by omega
    subst p
    exact (by decide : ¬ Nat.Prime 16) hp
