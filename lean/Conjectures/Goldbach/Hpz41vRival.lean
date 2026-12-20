import Mathlib.Data.Nat.GCD.Basic

theorem Conjectures.Goldbach.Hpz41vRival : (by
  classical
  exact
    ∀ (r a h p q X : ℕ), 0 < q → Nat.Coprime q p →
      ((∃ d : ℕ, X < d ∧ q*d = r*a*h*p) ↔
        q / Nat.gcd q (r*a) ∣ h ∧ q*X < r*a*h*p)) := by
  classical
  intro r a h p q X hq hqp
  set g := Nat.gcd q (r * a)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (r * a) hq
  have hgq : g ∣ q := Nat.gcd_dvd_left q (r * a)
  have hgra : g ∣ r * a := Nat.gcd_dvd_right q (r * a)
  have hq_eq : g * (q / g) = q := Nat.mul_div_cancel' hgq
  have hra_eq : g * (r * a / g) = r * a := Nat.mul_div_cancel' hgra
  have hcop : (q / g).Coprime (r * a / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  constructor
  · rintro ⟨d, hXd, hqd⟩
    refine ⟨?_, ?_⟩
    · have hq_dvd_rahp : q ∣ r * a * h * p := ⟨d, hqd.symm⟩
      have hq_dvd_rah : q ∣ r * a * h := hqp.dvd_of_dvd_mul_right hq_dvd_rahp
      rcases hq_dvd_rah with ⟨k, hk⟩
      have hdiv_dvd : q / g ∣ (r * a / g) * h := by
        refine ⟨k, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hg_pos
        calc
          g * ((r * a / g) * h) = (g * (r * a / g)) * h := (Nat.mul_assoc _ _ _).symm
          _ = r * a * h := by rw [hra_eq]
          _ = q * k := hk
          _ = (g * (q / g)) * k := by rw [hq_eq]
          _ = g * ((q / g) * k) := Nat.mul_assoc _ _ _
      exact hcop.dvd_of_dvd_mul_left hdiv_dvd
    · rw [← hqd]
      exact Nat.mul_lt_mul_of_pos_left hXd hq
  · rintro ⟨hqh, hqX⟩
    rcases hqh with ⟨k, hk⟩
    have hq_dvd_rah : q ∣ r * a * h := by
      refine ⟨(r * a / g) * k, ?_⟩
      calc
        r * a * h = (g * (r * a / g)) * ((q / g) * k) := by rw [hra_eq, hk]
        _ = (g * (q / g)) * ((r * a / g) * k) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (r * a / g) (q / g) k, ← Nat.mul_assoc]
        _ = q * ((r * a / g) * k) := by rw [hq_eq]
    have hq_dvd_rahp : q ∣ r * a * h * p := dvd_mul_of_dvd_left hq_dvd_rah p
    rcases hq_dvd_rahp with ⟨d, hd⟩
    refine ⟨d, ?_, hd.symm⟩
    rw [hd] at hqX
    exact Nat.lt_of_mul_lt_mul_left hqX
