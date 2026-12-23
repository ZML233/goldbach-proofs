import Mathlib

theorem Conjectures.CenterManuscripts.BaysIntegralCurve : (by
  classical
  exact ∀ m : ℤ, (2:ℝ)^m = 1+(m:ℝ) ↔ m = 0 ∨ m = 1) := by
  classical
  intro m
  have hpow : ∀ n : ℕ, 2 ≤ n → (n : ℝ) + 1 < (2 : ℝ)^n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0; norm_num at hn
      · by_cases hn1 : n = 1
        · subst hn1; norm_num
        · have hn2 : 2 ≤ n := by omega
          have ih' := ih hn2
          have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          have hcast : ((Nat.succ n : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
          calc ((Nat.succ n : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := hcast
            _ < 2 * ((n : ℝ) + 1) := by linarith
            _ < 2 * (2 : ℝ)^n := by nlinarith
            _ = (2 : ℝ)^(Nat.succ n) := by rw [pow_succ]; ring
  by_cases hneg : m < 0
  · have hpos : 0 < (2 : ℝ)^m := zpow_pos (by norm_num) m
    have hmle : m ≤ -1 := by omega
    have hle : (m : ℝ) ≤ -1 := by exact_mod_cast hmle
    constructor
    · intro heq
      have : 1 + (m : ℝ) ≤ 0 := by linarith
      linarith
    · rintro (rfl | rfl) <;> omega
  · have hmnn : 0 ≤ m := by omega
    let n : ℕ := m.toNat
    have hmn : (n : ℤ) = m := Int.toNat_of_nonneg hmnn
    have h2m : (2 : ℝ)^m = (2 : ℝ)^n := by
      rw [← hmn, zpow_natCast]
    have hmcast : (m : ℝ) = (n : ℝ) := by
      rw [← hmn]; push_cast; ring
    rw [h2m, hmcast]
    constructor
    · intro heq
      by_cases h0 : n = 0
      · left; rw [← hmn, h0]; norm_num
      · by_cases h1 : n = 1
        · right; rw [← hmn, h1]; norm_num
        · exfalso
          have hn2 : 2 ≤ n := by omega
          have hlt := hpow n hn2
          linarith
    · rintro (h | h)
      · have hn0 : n = 0 := by
          have hz : (n : ℤ) = 0 := by rw [hmn, h]
          exact_mod_cast hz
        rw [hn0]; norm_num
      · have hn1 : n = 1 := by
          have hz : (n : ℤ) = 1 := by rw [hmn, h]
          exact_mod_cast hz
        rw [hn1]; norm_num
