import Mathlib

theorem Conjectures.Bsd.ClosureBsdRankvarProportionalMidpoint : (by classical exact ∀ (f : ℚ → ℝ) (mid : ∀ x t, 0 < x → 0 < t → f x + f (x+t+t) ≤ f (x+t) + f (x+t)) (dbl : ∀ x, 0 < x → f (x+x) = f x + f x) (q : ℚ) (hq : 0 < q), f q = q * f 1) := by
  classical
  intro f mid dbl
  have hsuper : ∀ x y : ℚ, 0 < x → 0 < y → f x + f y ≤ f (x + y) := by
    intro x y hx hy
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have ht : 0 < (y - x) / 2 := by linarith
      have hm := mid x ((y - x) / 2) hx ht
      have h1 : x + (y - x) / 2 + (y - x) / 2 = y := by ring
      have h2 : x + (y - x) / 2 = (x + y) / 2 := by ring
      rw [h1, h2] at hm
      have hd := dbl ((x + y) / 2) (by linarith)
      have h3 : (x + y) / 2 + (x + y) / 2 = x + y := by ring
      rw [h3] at hd
      linarith
    · linarith [dbl x hx]
    · have ht : 0 < (x - y) / 2 := by linarith
      have hm := mid y ((x - y) / 2) hy ht
      have h1 : y + (x - y) / 2 + (x - y) / 2 = x := by ring
      have h2 : y + (x - y) / 2 = (x + y) / 2 := by ring
      rw [h1, h2] at hm
      have hd := dbl ((x + y) / 2) (by linarith)
      have h3 : (x + y) / 2 + (x + y) / 2 = x + y := by ring
      rw [h3] at hd
      linarith
  have hnat_ge : ∀ (n : ℕ) (x : ℚ), 1 ≤ n → 0 < x → (n : ℝ) * f x ≤ f ((n : ℚ) * x) := by
    intro n x hn hx
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp
      | succ m =>
        have hk : 1 ≤ m + 1 := Nat.succ_pos m
        have hpos : 0 < ((m + 1 : ℕ) : ℚ) * x := by positivity
        have hs := hsuper (((m + 1 : ℕ) : ℚ) * x) x hpos hx
        have hadd : ((m + 1 : ℕ) : ℚ) * x + x = ((m + 2 : ℕ) : ℚ) * x := by push_cast; ring
        rw [hadd] at hs
        have hih := ih hk
        have hstep1 : (((m + 1 : ℕ) : ℝ) + 1) * f x ≤ f ((((m + 1 : ℕ) : ℚ) + 1) * x) := by
          have heq : ((m + 2 : ℕ) : ℚ) * x = (((m + 1 : ℕ) : ℚ) + 1) * x := by push_cast; ring
          rw [heq] at hs
          linarith
        rw [show ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
            show ((m + 1 + 1 : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) + 1 by push_cast; ring]
        exact hstep1
  have hpow2 : ∀ (k : ℕ) (x : ℚ), 0 < x → f (((2 ^ k : ℕ) : ℚ) * x) = ((2 ^ k : ℕ) : ℝ) * f x := by
    intro k x hx
    induction k with
    | zero => simp
    | succ m ih =>
      have hpos : 0 < ((2 ^ m : ℕ) : ℚ) * x := by positivity
      have hd := dbl (((2 ^ m : ℕ) : ℚ) * x) hpos
      have hadd : ((2 ^ m : ℕ) : ℚ) * x + ((2 ^ m : ℕ) : ℚ) * x = ((2 ^ (m + 1) : ℕ) : ℚ) * x := by
        push_cast; ring
      rw [hadd, ih] at hd
      rw [hd]; push_cast; ring
  have hnat_eq : ∀ (n : ℕ) (x : ℚ), 1 ≤ n → 0 < x → f ((n : ℚ) * x) = (n : ℝ) * f x := by
    intro n x hn hx
    refine le_antisymm ?_ (hnat_ge n x hn hx)
    have hlt : n < 2 ^ n := Nat.lt_two_pow_self
    set m := 2 ^ n - n with hm_def
    have hm1 : 1 ≤ m := by omega
    have hnm : n + m = 2 ^ n := by omega
    have h1 := hsuper ((n : ℚ) * x) ((m : ℚ) * x) (by positivity) (by positivity)
    have h2 := hnat_ge m x hm1 hx
    have h3 : (n : ℚ) * x + (m : ℚ) * x = ((2 ^ n : ℕ) : ℚ) * x := by
      have : ((n : ℚ) + (m : ℚ)) = ((2 ^ n : ℕ) : ℚ) := by exact_mod_cast hnm
      rw [← add_mul, this]
    rw [h3, hpow2 n x hx] at h1
    have h4 : ((n : ℝ) + (m : ℝ)) = ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hnm
    have h5 : (n : ℝ) * f x + (m : ℝ) * f x = ((2 ^ n : ℕ) : ℝ) * f x := by
      rw [← add_mul, h4]
    linarith
  intro q hq
  have hp_pos : 0 < q.num := Rat.num_pos.mpr hq
  set p : ℕ := q.num.natAbs with hp_def
  have hp1 : 1 ≤ p := by omega
  have hp_cast : (p : ℚ) = (q.num : ℚ) := by
    have : (p : ℤ) = q.num := Int.natAbs_of_nonneg hp_pos.le
    exact_mod_cast this
  have hd1 : 1 ≤ q.den := q.den_pos
  have hq_eq : (q.den : ℚ) * q = (p : ℚ) := by
    rw [hp_cast]
    exact Rat.den_mul_eq_num q
  have hl : f ((q.den : ℚ) * q) = (q.den : ℝ) * f q := hnat_eq q.den q hd1 hq
  have hr : f ((p : ℚ) * 1) = (p : ℝ) * f 1 := hnat_eq p 1 hp1 (by norm_num)
  rw [mul_one] at hr
  rw [hq_eq, hr] at hl
  have hden_ne : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have hq_real : (q : ℝ) = (p : ℝ) / (q.den : ℝ) := by
    have : (q.den : ℝ) * (q : ℝ) = (p : ℝ) := by exact_mod_cast hq_eq
    field_simp [hden_ne]; linarith
  rw [hq_real]
  field_simp [hden_ne]
  linarith
