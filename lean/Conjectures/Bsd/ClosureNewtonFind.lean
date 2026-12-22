import Mathlib

theorem Conjectures.Bsd.ClosureNewtonFind : (by classical exact ∀ (d : ℤ), d ≠ 0 → ∀ (N : ℕ), ∃ p : ℕ, p.Prime ∧ max N 2 < p ∧ ∀ e : ℕ, ∃ a : ℤ, 0 ≤ a ∧ a < (p : ℤ) ^ e ∧ (p : ℤ) ^ e ∣ a ^ 2 * d - 1) := by
  intro d hd N
  let M : ℕ := max N 2
  have hM2 : 2 ≤ M := le_max_right N 2
  let a0 : ℤ := 2 * (Nat.factorial M : ℤ)
  have hfac : 2 ≤ Nat.factorial M := by
    calc
      2 = Nat.factorial 2 := rfl
      _ ≤ Nat.factorial M := Nat.factorial_le hM2
  have ha0 : 4 ≤ a0 := by
    have hfac' : (2 : ℤ) ≤ (Nat.factorial M : ℤ) := by exact_mod_cast hfac
    dsimp [a0]
    linarith
  have ha0sq : 16 ≤ a0 ^ 2 := by nlinarith
  have hne1 : (a0 ^ 2 * d - 1).natAbs ≠ 1 := by
    rcases (by omega : 1 ≤ d ∨ d ≤ -1) with hd1 | hd1
    · have hge : 15 ≤ a0 ^ 2 * d - 1 := by nlinarith
      omega
    · have hle : a0 ^ 2 * d - 1 ≤ -17 := by nlinarith
      omega
  obtain ⟨p, hp, hpdvd_nat⟩ := Nat.exists_prime_and_dvd hne1
  have hpdvd : (p : ℤ) ∣ a0 ^ 2 * d - 1 := Int.natCast_dvd.mpr hpdvd_nat
  have hMp : M < p := by
    by_contra hle
    have hle' : p ≤ M := Nat.le_of_not_lt hle
    have hpfac : p ∣ Nat.factorial M := Nat.dvd_factorial hp.pos hle'
    have hpa0 : (p : ℤ) ∣ a0 := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpfac) 2
    have hpa0sq : (p : ℤ) ∣ a0 ^ 2 * d := dvd_mul_of_dvd_left (dvd_pow hpa0 two_ne_zero) d
    have hp1 : (p : ℤ) ∣ 1 := by
      have hsub := dvd_sub hpa0sq hpdvd
      simpa using hsub
    have hp1_nat : p ∣ 1 := Int.natCast_dvd_natCast.mp hp1
    have hle1 : p ≤ 1 := Nat.le_of_dvd Nat.one_pos hp1_nat
    have hge2 : 2 ≤ p := hp.two_le
    omega
  refine ⟨p, hp, hMp, ?_⟩
  have hp2 : 2 < p := lt_of_le_of_lt hM2 hMp
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  obtain ⟨t, ht⟩ : ∃ t : ℤ, 2 * t = (p : ℤ) + 1 := ⟨(((p + 1) / 2 : ℕ) : ℤ), by omega⟩
  have hlift : ∀ n : ℕ, ∃ x : ℤ, (p : ℤ) ^ (n + 1) ∣ x ^ 2 * d - 1 := by
    intro n
    induction n with
    | zero => exact ⟨a0, by simpa using hpdvd⟩
    | succ n ih =>
      rcases ih with ⟨x, k, hk⟩
      refine ⟨x - t * k * x * (p : ℤ) ^ (n + 1),
        -k - ((p : ℤ) + 1) * k ^ 2 * (p : ℤ) ^ n +
          t ^ 2 * k ^ 2 * (1 + (p : ℤ) ^ (n + 1) * k) * (p : ℤ) ^ n, ?_⟩
      have hx2 : x ^ 2 * d = 1 + (p : ℤ) ^ (n + 1) * k := by linarith
      have hexp : (x - t * k * x * (p : ℤ) ^ (n + 1)) ^ 2 * d - 1 =
          (x ^ 2 * d - 1) - (2 * t) * k * (x ^ 2 * d) * (p : ℤ) ^ (n + 1) +
          t ^ 2 * k ^ 2 * (x ^ 2 * d) * ((p : ℤ) ^ (n + 1)) ^ 2 := by ring
      rw [hexp, hk, hx2, ht]
      ring
  intro e
  have hex : ∃ x : ℤ, (p : ℤ) ^ e ∣ x ^ 2 * d - 1 := by
    cases e with
    | zero => exact ⟨0, by simp⟩
    | succ n => exact hlift n
  rcases hex with ⟨x, hx⟩
  have hpos : (0 : ℤ) < (p : ℤ) ^ e := pow_pos (by exact_mod_cast hp.pos) e
  refine ⟨x % (p : ℤ) ^ e, Int.emod_nonneg x (ne_of_gt hpos), Int.emod_lt_of_pos x hpos, ?_⟩
  have hsub : (p : ℤ) ^ e ∣ x - x % (p : ℤ) ^ e := by
    refine ⟨x / (p : ℤ) ^ e, ?_⟩
    linarith [Int.mul_ediv_add_emod x ((p : ℤ) ^ e)]
  have hdiff : (p : ℤ) ^ e ∣ (x ^ 2 * d - 1) - ((x % (p : ℤ) ^ e) ^ 2 * d - 1) := by
    have heq : (x ^ 2 * d - 1) - ((x % (p : ℤ) ^ e) ^ 2 * d - 1) =
        (x - x % (p : ℤ) ^ e) * ((x + x % (p : ℤ) ^ e) * d) := by ring
    rw [heq]
    exact dvd_mul_of_dvd_left hsub _
  have hfin := dvd_sub hx hdiff
  simpa using hfin
