import Mathlib

theorem Conjectures.Goldbach.AnfwExpshiftOddBaseParityAndSinglePowerMisses : (by
  classical
  exact
    (∀ p a b c n : ℕ, p.Prime → p + 3 ^ a + 5 ^ b + 7 ^ c = 2 * n → 3 ≤ p ∧ 3 ≤ n) ∧
    (¬ ∃ p a : ℕ, p.Prime ∧ p + 3 ^ a = 36) ∧
    (¬ ∃ p a : ℕ, p.Prime ∧ p + 5 ^ a = 26) ∧
    (¬ ∃ p a : ℕ, p.Prime ∧ p + 7 ^ a = 16)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p a b c n hp h
    have h3 : (3 ^ a) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    have h5 : (5 ^ b) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    have h7 : (7 ^ c) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    have h3' : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by norm_num)
    have h5' : 1 ≤ 5 ^ b := Nat.one_le_pow _ _ (by norm_num)
    have h7' : 1 ≤ 7 ^ c := Nat.one_le_pow _ _ (by norm_num)
    have h2 := hp.two_le
    rcases hp.eq_two_or_odd with hp2 | hp2 <;> omega
  · rintro ⟨p, a, hp, h⟩
    by_cases ha : a ≤ 3
    · obtain rfl : p = 36 - 3 ^ a := by omega
      interval_cases a <;> norm_num at hp
    · have : 3 ^ (3+1) ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at this
      omega
  · rintro ⟨p, a, hp, h⟩
    by_cases ha : a ≤ 2
    · obtain rfl : p = 26 - 5 ^ a := by omega
      interval_cases a <;> norm_num at hp
    · have : 5 ^ (2+1) ≤ 5 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at this
      omega
  · rintro ⟨p, a, hp, h⟩
    by_cases ha : a ≤ 1
    · obtain rfl : p = 16 - 7 ^ a := by omega
      interval_cases a <;> norm_num at hp
    · have : 7 ^ (1+1) ≤ 7 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at this
      omega
