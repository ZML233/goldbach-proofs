import Mathlib

theorem Conjectures.Goldbach.AnfwConstellationCousinAndGaptensModThreeLock : (by
  classical
  exact
    (∀ p q : ℕ, p.Prime → (p + 4).Prime → q.Prime → (q + 4).Prime →
      5 ≤ p → 5 ≤ q → (p + q) % 3 = 2) ∧
    (∀ p q : ℕ, p.Prime → (p + 10).Prime → q.Prime → (q + 10).Prime →
      5 ≤ p → 5 ≤ q → (p + q) % 3 = 2)) := by
  have nz (n : ℕ) (h : n.Prime) (hn : 5 ≤ n) : n % 3 ≠ 0 := by
    intro he
    have hd := (Nat.dvd_of_mod_eq_zero he)
    have ht := (Nat.prime_def_lt.mp h).2 3 (by omega) hd
    omega
  constructor
  · intro p q hp hp4 hq hq4 bp bq
    have h₁ := nz p hp bp
    have h₂ := nz q hq bq
    have h₃ := nz (p + 4) hp4 (by omega)
    have h₄ := nz (q + 4) hq4 (by omega)
    omega
  · intro p q hp hp10 hq hq10 bp bq
    have h₁ := nz p hp bp
    have h₂ := nz q hq bq
    have h₃ := nz (p + 10) hp10 (by omega)
    have h₄ := nz (q + 10) hq10 (by omega)
    omega
