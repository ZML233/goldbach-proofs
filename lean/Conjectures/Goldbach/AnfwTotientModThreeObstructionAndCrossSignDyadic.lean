import Mathlib

theorem Conjectures.Goldbach.AnfwTotientModThreeObstructionAndCrossSignDyadic : (by
  classical
  exact
    (∀ p q : ℕ, p.Prime → q.Prime → 5 ≤ p → 5 ≤ q →
      (p - 1).Coprime 3 → (q - 1).Coprime 3 → (p + q) % 6 = 4) ∧
    (∀ k p q : ℕ, Odd p → Odd q → 3 ≤ p → 3 ≤ q →
      p + q = 4 * k + 6 → 2 ∣ Nat.gcd (p - 1) (q + 1) ∧ ¬ (4 ∣ Nat.gcd (p - 1) (q + 1)))) := by
  refine ⟨?_, ?_⟩
  · have hmod6 : ∀ r : ℕ, r.Prime → 5 ≤ r → (r - 1).Coprime 3 → r % 6 = 5 := by
      intro r hr h5 hc
      have h2 : r % 2 ≠ 0 := by
        intro h0
        have h2eq : 2 = r := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp (Nat.dvd_of_mod_eq_zero h0)
        omega
      have h3 : r % 3 ≠ 0 := by
        intro h0
        have h3eq : 3 = r := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp (Nat.dvd_of_mod_eq_zero h0)
        omega
      have h3sub : (r - 1) % 3 ≠ 0 := by
        intro h0
        have hdvd : 3 ∣ Nat.gcd (r - 1) 3 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl 3)
        rw [Nat.Coprime.gcd_eq_one hc] at hdvd
        rcases hdvd with ⟨c, hc1⟩
        omega
      have hr2 : r % 2 = 1 := by omega
      have hr3 : r % 3 = 2 := by omega
      omega
    intro p q hp hq h5p h5q hcp hcq
    have hp5 : p % 6 = 5 := hmod6 p hp h5p hcp
    have hq5 : q % 6 = 5 := hmod6 q hq h5q hcq
    omega
  · intro k p q hp hq h3p h3q heq
    rcases hp with ⟨a, ha⟩
    rcases hq with ⟨b, hb⟩
    refine ⟨?_, ?_⟩
    · exact Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    · intro h4
      have h4p : 4 ∣ p - 1 := dvd_trans h4 (Nat.gcd_dvd_left (p - 1) (q + 1))
      have h4q : 4 ∣ q + 1 := dvd_trans h4 (Nat.gcd_dvd_right (p - 1) (q + 1))
      have h4s : 4 ∣ (p - 1) + (q + 1) := Nat.dvd_add h4p h4q
      rcases h4s with ⟨c, hc⟩
      omega
