import Mathlib

theorem Conjectures.CenterManuscripts.PeriodTwelveClasses : (by
  classical
  exact let U := fun x : ℚ => ∃ n : ℤ, x = 2^n ∨ x = -(2^n); ∀ t x : ℚ, U t → U (1-t) → U x → ∃! p : ℚ × ℚ, p ∈ ({-1,1/2,2} : Finset ℚ) ×ˢ ({1,-1,2,-2} : Finset ℚ) ∧ p.1 = t ∧ ∃ q : ℚ, q ≠ 0 ∧ x = p.2*q^2) := by
  dsimp only
  intro t x ⟨a, ha⟩ ⟨b, hb⟩ ⟨n, hn⟩
  have ht_mem : t ∈ ({-1, 1/2, 2} : Finset ℚ) := by
    let k : ℕ := Int.toNat (max 0 (max (-a) (-b)))
    let A : ℕ := Int.toNat (a + (k : ℤ))
    let B : ℕ := Int.toNat (b + (k : ℤ))
    have hA : (A : ℤ) = a + (k : ℤ) := Int.toNat_of_nonneg (by omega)
    have hB : (B : ℤ) = b + (k : ℤ) := Int.toNat_of_nonneg (by omega)
    have h2pos : (2 : ℚ) ≠ 0 := by norm_num
    have htA : ((2 : ℚ) ^ a) * ((2 : ℚ) ^ k) = ((2 : ℕ) ^ A : ℚ) := by
      rw [← zpow_natCast (2 : ℚ) k, ← zpow_add₀ h2pos, ← hA, zpow_natCast]
      norm_cast
    have htB : ((2 : ℚ) ^ b) * ((2 : ℚ) ^ k) = ((2 : ℕ) ^ B : ℚ) := by
      rw [← zpow_natCast (2 : ℚ) k, ← zpow_add₀ h2pos, ← hB, zpow_natCast]
      norm_cast
    have hpow_ge : ∀ m : ℕ, 1 ≤ 2 ^ m := fun m => Nat.one_le_pow m 2 (by omega)
    have hpow_even : ∀ m : ℕ, 1 ≤ m → Even (2 ^ m) := by
      intro m hm
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      exact ⟨2 ^ j, by ring⟩
    have hpow_eq2 : ∀ m : ℕ, 2 ^ m = 2 → m = 1 := by
      intro m hm
      cases m with
      | zero => norm_num at hm
      | succ j =>
        cases j with
        | zero => rfl
        | succ r =>
          have h4 : 4 ≤ 2 ^ (r + 2) := by
            calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · have heqQ : ((2 ^ A + 2 ^ B : ℕ) : ℚ) = ((2 ^ k : ℕ) : ℚ) := by
        have h1 : t * (2 : ℚ) ^ k + (1 - t) * (2 : ℚ) ^ k = (2 : ℚ) ^ k := by ring
        rw [hb, ha, htA, htB] at h1
        push_cast at h1 ⊢
        exact h1
      have heq : 2 ^ A + 2 ^ B = 2 ^ k := by exact_mod_cast heqQ
      by_cases hk : k = 0
      · rw [hk] at heq
        have h1 := hpow_ge A
        have h2 := hpow_ge B
        omega
      · have hmin : A = 0 ∨ B = 0 := by omega
        have hke : Even (2 ^ k) := hpow_even k (by omega)
        rcases hmin with hA0 | hB0
        · rw [hA0] at heq
          by_cases hB0 : B = 0
          · rw [hB0] at heq
            have hk_eq := hpow_eq2 k (by omega)
            right; left
            rw [ha]
            have : a = -1 := by omega
            rw [this]; norm_num
          · rcases hke with ⟨u, hu⟩
            rcases hpow_even B (by omega) with ⟨v, hv⟩
            omega
        · rw [hB0] at heq
          by_cases hA0 : A = 0
          · rw [hA0] at heq
            have hk_eq := hpow_eq2 k (by omega)
            right; left
            rw [ha]
            have : a = -1 := by omega
            rw [this]; norm_num
          · rcases hke with ⟨u, hu⟩
            rcases hpow_even A (by omega) with ⟨v, hv⟩
            omega
    · have heqQ : ((2 ^ A : ℕ) : ℚ) = ((2 ^ B + 2 ^ k : ℕ) : ℚ) := by
        have h1 : t * (2 : ℚ) ^ k + (1 - t) * (2 : ℚ) ^ k = (2 : ℚ) ^ k := by ring
        rw [hb, ha, neg_mul, htA, htB] at h1
        push_cast at h1 ⊢; linarith
      have heq : 2 ^ A = 2 ^ B + 2 ^ k := by exact_mod_cast heqQ
      by_cases hk : k = 0
      · rw [hk] at heq
        by_cases hB0 : B = 0
        · rw [hB0] at heq
          have hA1 := hpow_eq2 A (by omega)
          right; right
          rw [ha]
          have : a = 1 := by omega
          rw [this]; norm_num
        · have hA1 : 1 ≤ A := by
            by_contra h
            have hA0 : A = 0 := by omega
            rw [hA0] at heq
            have hB1 := hpow_ge B
            omega
          rcases hpow_even A hA1 with ⟨u, hu⟩
          rcases hpow_even B (by omega) with ⟨v, hv⟩
          omega
      · have hmin : A = 0 ∨ B = 0 := by omega
        rcases hmin with hA0 | hB0
        · rw [hA0] at heq
          have h1 := hpow_ge B
          have h2 := hpow_ge k
          omega
        · rw [hB0] at heq
          have hA1 : 1 ≤ A := by
            by_contra h
            have hA0 : A = 0 := by omega
            rw [hA0] at heq
            have hk1 := hpow_ge k
            omega
          rcases hpow_even A hA1 with ⟨u, hu⟩
          rcases hpow_even k (by omega) with ⟨v, hv⟩
          omega
    · have heqQ : ((2 ^ B : ℕ) : ℚ) = ((2 ^ A + 2 ^ k : ℕ) : ℚ) := by
        have h1 : t * (2 : ℚ) ^ k + (1 - t) * (2 : ℚ) ^ k = (2 : ℚ) ^ k := by ring
        rw [hb, ha, neg_mul, htA, htB] at h1
        push_cast at h1 ⊢; linarith
      have heq : 2 ^ B = 2 ^ A + 2 ^ k := by exact_mod_cast heqQ
      by_cases hk : k = 0
      · rw [hk] at heq
        by_cases hA0 : A = 0
        · rw [hA0] at heq
          have hB1 := hpow_eq2 B (by omega)
          left
          rw [ha]
          have : a = 0 := by omega
          rw [this]; norm_num
        · have hB1 : 1 ≤ B := by
            by_contra h
            have hB0 : B = 0 := by omega
            rw [hB0] at heq
            have hA1 := hpow_ge A
            omega
          rcases hpow_even B hB1 with ⟨u, hu⟩
          rcases hpow_even A (by omega) with ⟨v, hv⟩
          omega
      · have hmin : A = 0 ∨ B = 0 := by omega
        rcases hmin with hA0 | hB0
        · rw [hA0] at heq
          have hB1 : 1 ≤ B := by
            by_contra h
            have hB0 : B = 0 := by omega
            rw [hB0] at heq
            have hk1 := hpow_ge k
            omega
          rcases hpow_even B hB1 with ⟨u, hu⟩
          rcases hpow_even k (by omega) with ⟨v, hv⟩
          omega
        · rw [hB0] at heq
          have h1 := hpow_ge A
          have h2 := hpow_ge k
          omega
    · have h1 : t * (2 : ℚ) ^ k + (1 - t) * (2 : ℚ) ^ k = (2 : ℚ) ^ k := by ring
      rw [hb, ha, neg_mul, neg_mul, htA, htB] at h1
      have hpos : (0 : ℚ) < ((2 : ℕ) ^ A : ℚ) + ((2 : ℕ) ^ B : ℚ) + ((2 : ℕ) ^ k : ℚ) := by positivity
      have hzero : ((2 : ℕ) ^ A : ℚ) + ((2 : ℕ) ^ B : ℚ) + ((2 : ℕ) ^ k : ℚ) = 0 := by push_cast at h1 ⊢; linarith
      linarith
  have hno_sqrt2 : ∀ r : ℚ, r ^ 2 ≠ 2 := by
    intro r hr
    have hmul : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
      have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.pos.ne'
      have hnd := Rat.num_div_den r
      rw [← hnd] at hr
      field_simp [hd] at hr
      linarith
    have hZ : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by exact_mod_cast hmul
    have hN : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by
      have habs := congrArg Int.natAbs hZ
      simp [Int.natAbs_mul, Int.natAbs_pow] at habs
      exact habs
    have h2a : 2 ∣ r.num.natAbs := by
      have hsq : 2 ∣ r.num.natAbs ^ 2 := ⟨r.den ^ 2, hN⟩
      exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two hsq
    rcases h2a with ⟨u, hu⟩
    rw [hu] at hN
    have h2b : 2 ∣ r.den ^ 2 := ⟨u ^ 2, by linarith⟩
    have h2den : 2 ∣ r.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2b
    have hgcd : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd ⟨u, hu⟩ h2den
    rw [r.reduced.gcd_eq_one] at hgcd
    omega
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  have hsq_pos : ∀ m : ℤ, ((2 : ℚ) ^ m) ≠ 0 := fun m => zpow_ne_zero m h2ne
  have hex_rep : ∃ c ∈ ({1, -1, 2, -2} : Finset ℚ), ∃ q : ℚ, q ≠ 0 ∧ x = c * q ^ 2 := by
    let m : ℤ := n / 2
    by_cases hpar : n = 2 * m
    · rcases hn with hn | hn
      · refine ⟨1, by norm_num, (2 : ℚ) ^ m, hsq_pos m, ?_⟩
        rw [hn, hpar, one_mul, ← zpow_natCast ((2 : ℚ) ^ m) 2, ← zpow_mul]
        congr 1; ring
      · refine ⟨-1, by norm_num, (2 : ℚ) ^ m, hsq_pos m, ?_⟩
        rw [hn, hpar, neg_one_mul, ← zpow_natCast ((2 : ℚ) ^ m) 2, ← zpow_mul]
        congr 1; ring
    · have hodd : n = 2 * m + 1 := by omega
      rcases hn with hn | hn
      · refine ⟨2, by norm_num, (2 : ℚ) ^ m, hsq_pos m, ?_⟩
        rw [hn, hodd, zpow_add₀ h2ne, zpow_one, mul_comm ((2 : ℚ) ^ (2 * m)) 2,
            ← zpow_natCast ((2 : ℚ) ^ m) 2, ← zpow_mul]
        congr 2; ring
      · refine ⟨-2, by norm_num, (2 : ℚ) ^ m, hsq_pos m, ?_⟩
        rw [hn, hodd, zpow_add₀ h2ne, zpow_one,
            ← zpow_natCast ((2 : ℚ) ^ m) 2, ← zpow_mul]
        have heq_exp : m * ((2 : ℕ) : ℤ) = 2 * m := by norm_num; ring
        rw [heq_exp]
        ring
  rcases hex_rep with ⟨c, hc, q, hq, hx⟩
  refine ⟨(t, c), ⟨Finset.mem_product.mpr ⟨ht_mem, hc⟩, rfl, q, hq, hx⟩, ?_⟩
  rintro ⟨t', c'⟩ ⟨hmem, rfl, q', hq', hx'⟩
  have hc' : c' ∈ ({1, -1, 2, -2} : Finset ℚ) := (Finset.mem_product.mp hmem).2
  have heq : c' * q' ^ 2 = c * q ^ 2 := hx'.symm.trans hx
  have hqsq : 0 < q ^ 2 := sq_pos_of_ne_zero hq
  have hq'sq : 0 < q' ^ 2 := sq_pos_of_ne_zero hq'
  have hcc : c' = c := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hc'
    rcases hc with rfl | rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | linarith
      | (exfalso; apply hno_sqrt2 (q' / q); field_simp [hq]; linarith)
      | (exfalso; apply hno_sqrt2 (q / q'); field_simp [hq']; linarith)
  exact Prod.ext rfl hcc
