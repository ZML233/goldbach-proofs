import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.AnfwPolyshiftCenteredSquareFortyAndFourfoldPronicLock : (by
  classical
  exact
    (¬ ∃ p m : ℕ, p.Prime ∧ p + (2 * m ^ 2 + 2 * m + 1) = 40) ∧
    (∀ k : ℕ, ¬ ∃ p m : ℕ, p.Prime ∧
      p + 4 * m * (m + 1) = 4 * (15 * k + 9) ^ 2 - 1)) := by
  constructor
  · rintro ⟨p, m, hp, h⟩
    have hm : m ≤ 3 := by
      by_contra hgt
      have h4 : 4 ≤ m := by omega
      nlinarith
    have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have hp39 : p = 39 := by omega
      subst hp39
      rcases hp.eq_one_or_self_of_dvd 3 ⟨13, rfl⟩ with h1 | h2 <;> omega
    · have hp35 : p = 35 := by omega
      subst hp35
      rcases hp.eq_one_or_self_of_dvd 5 ⟨7, rfl⟩ with h1 | h2 <;> omega
    · have hp27 : p = 27 := by omega
      subst hp27
      rcases hp.eq_one_or_self_of_dvd 3 ⟨9, rfl⟩ with h1 | h2 <;> omega
    · have hp15 : p = 15 := by omega
      subst hp15
      rcases hp.eq_one_or_self_of_dvd 3 ⟨5, rfl⟩ with h1 | h2 <;> omega
  · rintro k ⟨p, m, hp, h⟩
    set R : ℕ := 15 * k + 9 with hR
    have hR1 : 1 ≤ 4 * R ^ 2 := by nlinarith
    have hsq : p + (2 * m + 1) ^ 2 = (2 * R) ^ 2 := by
      have h1 : p + 4 * m * (m + 1) + 1 = 4 * R ^ 2 := by omega
      nlinarith
    have hle : 2 * m + 1 ≤ 2 * R := by
      by_contra hgt
      have : 2 * R + 1 ≤ 2 * m + 1 := by omega
      nlinarith
    set a : ℕ := 2 * R - (2 * m + 1)
    have ha : a + (2 * m + 1) = 2 * R := by omega
    have hfac : a * (2 * R + (2 * m + 1)) = p := by nlinarith
    have hdvd : a ∣ p := ⟨2 * R + (2 * m + 1), hfac.symm⟩
    rcases hp.eq_one_or_self_of_dvd a hdvd with ha1 | hap
    · have hfac1 : 2 * R + (2 * m + 1) = p := by
        simpa [ha1] using hfac
      have hp_eq : p = 5 * (12 * k + 7) := by omega
      rcases hp.eq_one_or_self_of_dvd 5 ⟨12 * k + 7, hp_eq⟩ with h1 | h2 <;> omega
    · have h2 : 2 ≤ 2 * R + (2 * m + 1) := by omega
      nlinarith [hp.two_le]
