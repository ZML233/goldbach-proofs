import Mathlib.Tactic

open scoped BigOperators

theorem Conjectures.Goldbach.Hpj18vThreeGaps : (by
  classical
  exact
    ∀ M m s : ℕ,
    ((∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ M ∧
        a+b+c = m ∧ a^2+b^2+c^2 = s) ↔
     (∃ u v : ℕ, 3*s = m^2 + 2*(u^2+u*v+v^2) ∧
        2*u+v+3 ≤ m ∧ 3 ∣ (m-(2*u+v)) ∧ m+u+2*v ≤ 3*M))) := by
  classical
  intro M m s
  constructor
  · rintro ⟨a, b, c, ha0, hab, hbc, hcM, hm, hs⟩
    set u : ℕ := b - a with hu
    set v : ℕ := c - b with hv
    have hb : b = a + u := by
      rw [hu]
      exact (Nat.add_sub_of_le hab).symm
    have hc : c = a + u + v := by
      rw [hv]
      omega
    refine ⟨u, v, ?_, ?_, ?_, ?_⟩
    · rw [← hs, ← hm, hb, hc]
      ring
    · rw [← hm, hb, hc]
      omega
    · refine ⟨a, ?_⟩
      rw [← hm, hb, hc]
      omega
    · rw [← hm, hb, hc]
      rw [hc] at hcM
      omega
  · rintro ⟨u, v, hs, hmle, hdvd, hM⟩
    obtain ⟨q, hq⟩ := hdvd
    have hm_eq : m = 3*q + 2*u + v := by omega
    have hqpos : 0 < q := by omega
    refine ⟨q, q + u, q + u + v, hqpos, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · rw [hm_eq] at hM
      omega
    · rw [hm_eq]
      ring
    · have hcalc : 3 * (q^2 + (q+u)^2 + (q+u+v)^2)
          = m^2 + 2*(u^2 + u*v + v^2) := by
        rw [hm_eq]
        ring
      omega
