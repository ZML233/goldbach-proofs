import Mathlib

theorem Conjectures.Goldbach.AnfwExpshiftTwoOddPowersEvenCollapseAndFourteen :
    ((∀ p a b n : ℕ, p.Prime → p + 3 ^ a + 5 ^ b = 2 * n → p = 2 ∧ 3 ^ a + 5 ^ b = 2 * n - 2) ∧
    (¬ ∃ p a b : ℕ, p.Prime ∧ p + 3 ^ a + 5 ^ b = 14) ∧
    (∀ p a b c n : ℕ, p.Prime → p + 2 ^ (a + 1) + 3 ^ b + 5 ^ c = 2 * n + 1 → 3 ≤ p ∧ 3 ≤ n)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p a b n hp h
    have h3 : Odd (3 ^ a) := (show Odd (3:ℕ) from ⟨1, by norm_num⟩).pow
    have h5 : Odd (5 ^ b) := (show Odd (5:ℕ) from ⟨2, by norm_num⟩).pow
    have hs : Even (3 ^ a + 5 ^ b) := h3.add_odd h5
    obtain ⟨t, ht⟩ := hs
    have hp2 : p = 2 := by
      rcases hp.eq_two_or_odd with h2 | ho
      · exact h2
      · exfalso
        omega
    refine ⟨hp2, ?_⟩
    omega
  · rintro ⟨p, a, b, hp, h⟩
    have ha : a ≤ 2 := by
      by_contra hc
      have h3a : 3 ≤ a := by omega
      have h27 : 3 ^ 3 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) h3a
      have hpos : 1 ≤ 5 ^ b := by have := pow_pos (by norm_num : (0:ℕ) < 5) b; omega
      omega
    have hb : b ≤ 1 := by
      by_contra hc
      have h5b : 2 ≤ b := by omega
      have h25 : 5 ^ 2 ≤ 5 ^ b := Nat.pow_le_pow_right (by norm_num) h5b
      have hpos : 1 ≤ 3 ^ a := by have := pow_pos (by norm_num : (0:ℕ) < 3) a; omega
      omega
    have hc : 1 ≤ 3 ^ a := by have := pow_pos (by norm_num : (0:ℕ) < 3) a; omega
    have hd : 1 ≤ 5 ^ b := by have := pow_pos (by norm_num : (0:ℕ) < 5) b; omega
    have hp14 : p ≤ 14 := by omega
    interval_cases a <;> interval_cases b <;> interval_cases p <;> norm_num at *
  · intro p a b c n hp h
    have h2 : Even (2 ^ (a + 1)) := ⟨2 ^ a, by rw [pow_succ]; ring⟩
    have h3 : Odd (3 ^ b) := (show Odd (3:ℕ) from ⟨1, by norm_num⟩).pow
    have h5 : Odd (5 ^ c) := (show Odd (5:ℕ) from ⟨2, by norm_num⟩).pow
    have hs : Even (2 ^ (a + 1) + 3 ^ b + 5 ^ c) := by
      have h35 : Even (3 ^ b + 5 ^ c) := h3.add_odd h5
      obtain ⟨u, hu⟩ := h2
      obtain ⟨v, hv⟩ := h35
      exact ⟨u + v, by omega⟩
    have hp3 : 3 ≤ p := by
      rcases hp.eq_two_or_odd with h2p | ho
      · exfalso
        obtain ⟨u, hu⟩ := hs
        omega
      · have := hp.two_le
        omega
    have hn3 : 3 ≤ n := by
      have h1 : 1 ≤ 3 ^ b := by have := pow_pos (by norm_num : (0:ℕ) < 3) b; omega
      have h2' : 1 ≤ 5 ^ c := by have := pow_pos (by norm_num : (0:ℕ) < 5) c; omega
      have h3' : 2 ≤ 2 ^ (a + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact ⟨hp3, hn3⟩
