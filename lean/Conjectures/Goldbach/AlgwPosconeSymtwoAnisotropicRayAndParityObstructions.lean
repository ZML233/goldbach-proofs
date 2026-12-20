import Mathlib

theorem Conjectures.Goldbach.AlgwPosconeSymtwoAnisotropicRayAndParityObstructions : (by
  classical
  exact
    (∀ a₁ b₁ d₁ a₂ b₂ d₂ : ℤ,
      Odd (a₁ * d₁ - b₁ ^ 2) → Odd (a₂ * d₂ - b₂ ^ 2) →
      ¬ (Even (a₁ + a₂) ∧ Odd (b₁ + b₂) ∧ Even (d₁ + d₂))) ∧
    (∀ k : ℕ, ¬ ∃ a₁ b₁ d₁ a₂ b₂ d₂ : ℤ,
      0 < a₁ ∧ 0 < b₁ ∧ 0 < d₁ ∧ 0 < a₂ ∧ 0 < b₂ ∧ 0 < d₂ ∧
      0 < a₁ * d₁ - b₁ ^ 2 ∧ (a₁ * d₁ - b₁ ^ 2).natAbs.Prime ∧
      0 < a₂ * d₂ - b₂ ^ 2 ∧ (a₂ * d₂ - b₂ ^ 2).natAbs.Prime ∧
      a₁ + a₂ = 4 + 9 * (2 * (k : ℤ) + 1) ∧ b₁ + b₂ = 2 ∧ d₁ + d₂ = 2)) := by
  refine ⟨?_, ?_⟩
  · intro a₁ b₁ d₁ a₂ b₂ d₂ h1 h2 ⟨ha, hb, hd⟩
    rw [Int.odd_iff] at h1 h2 hb
    rw [Int.even_iff] at ha hd
    have e1 : (a₁ * d₁ - b₁ ^ 2) % 2 = ((a₁ % 2) * (d₁ % 2) - (b₁ % 2) ^ 2) % 2 := by
      simp [Int.sub_emod, Int.mul_emod, pow_two]
    have e2 : (a₂ * d₂ - b₂ ^ 2) % 2 = ((a₂ % 2) * (d₂ % 2) - (b₂ % 2) ^ 2) % 2 := by
      simp [Int.sub_emod, Int.mul_emod, pow_two]
    have ha1 : a₁ % 2 = 0 ∨ a₁ % 2 = 1 := by omega
    have hb1 : b₁ % 2 = 0 ∨ b₁ % 2 = 1 := by omega
    have hd1 : d₁ % 2 = 0 ∨ d₁ % 2 = 1 := by omega
    have ha2 : a₂ % 2 = a₁ % 2 := by omega
    have hd2 : d₂ % 2 = d₁ % 2 := by omega
    have hb2 : b₂ % 2 = 1 - b₁ % 2 := by omega
    rw [ha2, hd2, hb2] at e2
    rcases ha1 with h | h <;> rcases hb1 with h' | h' <;> rcases hd1 with h'' | h'' <;>
      simp only [h, h', h''] at e1 e2 <;> omega
  · rintro k ⟨a₁, b₁, d₁, a₂, b₂, d₂, ha1, hb1, hd1, ha2, hb2, hd2, hp1, hpr1, hp2, hpr2, hsa, hsb, hsd⟩
    obtain rfl : b₁ = 1 := by omega
    obtain rfl : b₂ = 1 := by omega
    obtain rfl : d₁ = 1 := by omega
    obtain rfl : d₂ = 1 := by omega
    simp only [mul_one, one_pow] at hp1 hpr1 hp2 hpr2
    -- one of the two primes is even
    have hpar : (a₁ - 1) % 2 = 0 ∨ (a₂ - 1) % 2 = 0 := by omega
    have key : ∀ x y : ℤ, 0 < x → 0 < y → x.natAbs.Prime → y.natAbs.Prime → x % 2 = 0 →
        x + y = 18 * (k : ℤ) + 11 → False := by
      intro x y hx hy px py hx2 hxy
      have hx2' : x.natAbs = 2 := by
        have : 2 ∣ x.natAbs := by omega
        exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two px).mp this).symm
      have hxv : x = 2 := by omega
      have hyv : y = 9 * (2 * (k : ℤ) + 1) := by omega
      have h3 : 3 ∣ y.natAbs := by
        rw [hyv]; exact ⟨3 * (2 * k + 1), by omega⟩
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three py).mp h3
      omega
    rcases hpar with h | h
    · exact key _ _ hp1 hp2 hpr1 hpr2 h (by omega)
    · exact key _ _ hp2 hp1 hpr2 hpr1 h (by omega)
