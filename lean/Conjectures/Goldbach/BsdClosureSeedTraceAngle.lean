import Mathlib

theorem Conjectures.Goldbach.BsdClosureSeedTraceAngle : (by classical exact ∀ {p : Nat.Primes} {θ : ℝ}, 4 < p.val → θ ∈ Set.Icc 0 Real.pi → (∃ a : ℤ, 2 * Real.sqrt (p.val : ℝ) * Real.cos θ = a) → θ ≠ Real.pi / 2 → Irrational (θ / Real.pi)) := by
  intro p θ hp4 hθ ⟨a, ha⟩ hθ_ne
  have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast (show 0 < p.val by omega)
  have hsqrt_pos : 0 < Real.sqrt (p.val : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqrt_sq : Real.sqrt (p.val : ℝ) ^ 2 = (p.val : ℝ) := Real.sq_sqrt hp_pos.le
  -- Show a ≠ 0
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at ha
    have hcos0 : Real.cos θ = 0 := by
      have h2 : 2 * Real.sqrt (p.val : ℝ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp ha).resolve_left h2
    have hmem : θ = Real.pi / 2 := by
      have h1 : θ ∈ Set.Icc 0 Real.pi := hθ
      rw [← Real.cos_pi_div_two] at hcos0
      exact Real.strictAntiOn_cos.injOn h1 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos0
    exact hθ_ne hmem
  -- Show ¬ (p : ℤ) ∣ a
  have hp_not_dvd_a : ¬ (p.val : ℤ) ∣ a := by
    rintro ⟨b, hb⟩
    have hb_ne : b ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hb
      exact ha_ne hb
    have hb_sq : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ |b| := Int.one_le_abs hb_ne
      have : (1 : ℤ) ≤ b ^ 2 := by nlinarith [sq_abs b]
      exact_mod_cast this
    have hcos_sq : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
    have ha_sq : (a : ℝ) ^ 2 ≤ 4 * (p.val : ℝ) := by
      calc (a : ℝ) ^ 2 = (2 * Real.sqrt (p.val : ℝ) * Real.cos θ) ^ 2 := by rw [← ha]
        _ = 4 * Real.sqrt (p.val : ℝ) ^ 2 * Real.cos θ ^ 2 := by ring
        _ = 4 * (p.val : ℝ) * Real.cos θ ^ 2 := by rw [hsqrt_sq]
        _ ≤ 4 * (p.val : ℝ) * 1 := by gcongr
        _ = 4 * (p.val : ℝ) := mul_one _
    have hab : (a : ℝ) = (p.val : ℝ) * (b : ℝ) := by exact_mod_cast hb
    have hp4_r : (4 : ℝ) < (p.val : ℝ) := by exact_mod_cast hp4
    rw [hab] at ha_sq
    have h1 : (p.val : ℝ) ^ 2 * 1 ≤ (p.val : ℝ) ^ 2 * (b : ℝ) ^ 2 := by gcongr
    have h2 : (p.val : ℝ) ^ 2 ≤ 4 * (p.val : ℝ) := by linarith
    nlinarith
  -- Assume θ / π is rational
  rw [Irrational]
  rintro ⟨q, hq⟩
  set n : ℕ := q.den
  set m : ℤ := q.num
  have hn_pos : 0 < n := q.pos
  have hθ_eq : (n : ℝ) * θ = (m : ℝ) * Real.pi := by
    have hq_eq : (q : ℝ) = (m : ℝ) / (n : ℝ) := Rat.cast_def q
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
    have h1 : (m : ℝ) / (n : ℝ) = θ / Real.pi := by rw [← hq_eq, hq]
    field_simp at h1
    linarith
  have hcos_n_sq : Real.cos ((n : ℝ) * θ) ^ 2 = 1 := by
    rw [hθ_eq, Real.cos_int_mul_pi]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    norm_num
  -- Define integer recurrence w k = 2 * (√p)^k * cos(k * θ)
  let step : ℤ × ℤ → ℤ × ℤ := fun x => (x.2, a * x.2 - (p.val : ℤ) * x.1)
  let pair : ℕ → ℤ × ℤ := fun k => Nat.iterate step k (2, a)
  let w : ℕ → ℤ := fun k => (pair k).1
  have hw0 : w 0 = 2 := rfl
  have hw1 : w 1 = a := rfl
  have hw_rec : ∀ k : ℕ, w (k + 2) = a * w (k + 1) - (p.val : ℤ) * w k := by
    intro k
    change (step^[k + 2] (2, a)).1 = a * (step^[k + 1] (2, a)).1 - (p.val : ℤ) * (step^[k] (2, a)).1
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  -- Verify (w k : ℝ) = 2 * √p ^ k * cos (k * θ)
  have hw_eq : ∀ k : ℕ, (w k : ℝ) = 2 * Real.sqrt (p.val : ℝ) ^ k * Real.cos ((k : ℝ) * θ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 => simp [hw0]
      | 1 =>
        simp [hw1]
        linarith
      | k + 2 =>
        have ih0 := ih k (by omega)
        have ih1 := ih (k + 1) (by omega)
        have hrec_r : (w (k + 2) : ℝ) = (a : ℝ) * (w (k + 1) : ℝ) - (p.val : ℝ) * (w k : ℝ) := by
          exact_mod_cast hw_rec k
        have htrig : Real.cos (((k + 2 : ℕ) : ℝ) * θ) =
            2 * Real.cos θ * Real.cos (((k + 1 : ℕ) : ℝ) * θ) - Real.cos ((k : ℝ) * θ) := by
          have hadd := Real.cos_add (((k + 1 : ℕ) : ℝ) * θ) θ
          have hsub := Real.cos_sub (((k + 1 : ℕ) : ℝ) * θ) θ
          have h1 : (((k + 2 : ℕ) : ℝ) * θ) = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
          have h2 : ((k : ℝ) * θ) = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
          rw [h1, h2]
          linarith
        rw [hrec_r, ih1, ih0, ← ha, htrig]
        calc
          2 * Real.sqrt (p.val : ℝ) * Real.cos θ *
                (2 * Real.sqrt (p.val : ℝ) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) -
              (p.val : ℝ) * (2 * Real.sqrt (p.val : ℝ) ^ k * Real.cos ((k : ℝ) * θ))
            = 2 * Real.sqrt (p.val : ℝ) ^ (k + 2) *
                (2 * Real.cos θ * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) -
              2 * Real.sqrt (p.val : ℝ) ^ (k + 2) * Real.cos ((k : ℝ) * θ) := by
              rw [show Real.sqrt (p.val : ℝ) ^ (k + 2) = Real.sqrt (p.val : ℝ) ^ k * Real.sqrt (p.val : ℝ) ^ 2 by ring,
                  hsqrt_sq]
              simp only [show Real.sqrt (p.val : ℝ) ^ (k + 1) = Real.sqrt (p.val : ℝ) ^ k * Real.sqrt (p.val : ℝ) by ring]
              ring_nf
              rw [hsqrt_sq]
              ring
          _ = 2 * Real.sqrt (p.val : ℝ) ^ (k + 2) *
                (2 * Real.cos θ * Real.cos (((k + 1 : ℕ) : ℝ) * θ) - Real.cos ((k : ℝ) * θ)) := by ring
  -- Verify (p : ℤ) ∣ w (k + 1) - a ^ (k + 1)
  have hw_mod : ∀ k : ℕ, (p.val : ℤ) ∣ w (k + 1) - a ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      simp [hw1]
    | succ k ih =>
      have h : w (k + 2) - a ^ (k + 2) = a * (w (k + 1) - a ^ (k + 1)) - (p.val : ℤ) * w k := by
        rw [hw_rec k]
        ring
      rw [h]
      exact dvd_sub (dvd_mul_of_dvd_right ih a) (dvd_mul_right _ _)
  -- Evaluate at n
  have hwn_sq_r : ((w n : ℤ) : ℝ) ^ 2 = ((4 * (p.val : ℤ) ^ n : ℤ) : ℝ) := by
    rw [hw_eq n]
    calc (2 * Real.sqrt (p.val : ℝ) ^ n * Real.cos ((n : ℝ) * θ)) ^ 2
        = 4 * (Real.sqrt (p.val : ℝ) ^ 2) ^ n * Real.cos ((n : ℝ) * θ) ^ 2 := by ring
      _ = 4 * (p.val : ℝ) ^ n * 1 := by rw [hsqrt_sq, hcos_n_sq]
      _ = ((4 * (p.val : ℤ) ^ n : ℤ) : ℝ) := by push_cast; ring
  have hwn_sq : w n ^ 2 = 4 * (p.val : ℤ) ^ n := by exact_mod_cast hwn_sq_r
  have hp_prime_int : Prime (p.val : ℤ) := Nat.prime_iff_prime_int.mp p.prop
  have hp_dvd_wn_sq : (p.val : ℤ) ∣ w n ^ 2 := by
    rw [hwn_sq]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ hn_pos.ne') _
  have hp_dvd_wn : (p.val : ℤ) ∣ w n := hp_prime_int.dvd_of_dvd_pow hp_dvd_wn_sq
  have hp_dvd_diff : (p.val : ℤ) ∣ w n - a ^ n := by
    have := hw_mod (n - 1)
    rwa [Nat.sub_add_cancel hn_pos] at this
  have hp_dvd_an : (p.val : ℤ) ∣ a ^ n := by
    have h : a ^ n = w n - (w n - a ^ n) := by ring
    rw [h]
    exact dvd_sub hp_dvd_wn hp_dvd_diff
  exact hp_not_dvd_a (hp_prime_int.dvd_of_dvd_pow hp_dvd_an)
