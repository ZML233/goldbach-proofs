import Conjectures.TriangleLogSaving.Fb13.FBRam

namespace FB
open Finset Filter
open scoped Classical
open Real (log)

private theorem phi_cases (q : ℕ) :
    q ≤ q.totient ^ 2 ∨ (2 ∣ q ∧ q ≤ 2 * q.totient ^ 2) := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => exact Or.inl (Nat.zero_le _)
  | prime_pow p n hp =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.totient_prime_pow_succ hp, pow_succ p n, mul_pow]
      have hs : p^n ≤ (p^n)^2 := Nat.le_self_pow (by decide) _
      by_cases h : p = 2
      · subst p
        right
        refine ⟨dvd_mul_left _ _, ?_⟩
        simpa only [show 2 - 1 = (1 : ℕ) by decide, one_pow, one_mul, mul_one, mul_comm] using
          Nat.mul_le_mul_right 2 hs
      left
      have hp' : 3 ≤ p := by
        have := hp.two_le
        omega
      have h₁ : 2 ≤ p-1 := by omega
      have h₂ : p = (p-1) + 1 := by omega
      exact Nat.mul_le_mul hs (by nlinarith)
  | coprime a b _ _ hab ha hb =>
    rw [Nat.totient_mul hab, mul_pow]
    rcases ha with ha | ⟨da, ha⟩ <;> rcases hb with hb | ⟨db, hb⟩
    · exact Or.inl (Nat.mul_le_mul ha hb)
    · right
      refine ⟨dvd_mul_of_dvd_right db _, ?_⟩
      simpa only [mul_left_comm (a.totient ^ 2) 2] using Nat.mul_le_mul ha hb
    · right
      refine ⟨dvd_mul_of_dvd_left da _, ?_⟩
      simpa only [mul_assoc] using Nat.mul_le_mul ha hb
    · have h := Nat.dvd_gcd da db
      rw [hab.gcd_eq_one] at h
      exact absurd h (by decide)

theorem phi_bound : PhiBound := by
  intro q _
  have h : q ≤ 2 * q.totient ^ 2 := by
    rcases phi_cases q with h | h
    · omega
    exact h.2
  exact_mod_cast h

theorem cap_small (k D : ℕ) : ∀ᶠ X : ℕ in atTop, (cap (2*X):ℝ)^k ≤ PF.save X D := by
  let K := 2 * (240 * k) + D
  have hs := (isLittleO_log_rpow_rpow_atTop (K:ℝ)
    (show (0:ℝ) < 1 by norm_num)).def (show (0:ℝ) < 1 by norm_num)
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually hs,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2)] with X hx h hL
  change 2 ≤ log X at hL
  have hpos : 0 < log X := by linarith
  have hx' : 0 < (X:ℝ) := by positivity
  have hlog : log ((2*X:ℕ):ℝ) = log 2 + log X := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hx'.ne']
  have hlog₀ : 0 ≤ log ((2*X:ℕ):ℝ) := by linarith [Real.log_two_gt_d9]
  have hlog₂ : log ((2*X:ℕ):ℝ) ≤ (log X)^2 := by nlinarith [Real.log_two_lt_d9]
  have hc : (cap (2*X):ℝ) ≤ ((log X)^2)^240 :=
    (Nat.floor_le (pow_nonneg hlog₀ 240)).trans (pow_le_pow_left₀ hlog₀ hlog₂ 240)
  rw [PF.save, le_div_iff₀ (pow_pos hpos D)]
  calc
    _ ≤ (((log X)^2)^240)^k * (log X)^D :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc k) (by positivity)
    _ = (log X)^K := by rw [← pow_mul, ← pow_mul, ← pow_add]
    _ ≤ X := by
      rw [Real.rpow_one, Real.rpow_natCast, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hx'.le] at h
      exact (le_abs_self _).trans h

theorem cap_mono {m n : ℕ} (hm : 1 ≤ m) (hle : m ≤ n) : cap m ≤ cap n := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  exact Nat.floor_mono (pow_le_pow_left₀ (Real.log_nonneg hm')
    (Real.log_le_log (by linarith) (Nat.cast_le.mpr hle)) 240)

end FB
