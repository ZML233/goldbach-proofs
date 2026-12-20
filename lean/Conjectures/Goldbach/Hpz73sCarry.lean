import Mathlib

theorem Conjectures.Goldbach.Hpz73sCarry : (by
  classical
  exact
    ∀ (q a h : ℕ), Odd q → a < q → 0 < h → h < q →
      let d := Nat.gcd h q
      let f := fun k : ℕ => ((q*k+a)^2 / q^2) % q
      let C := (Finset.range 2).filter fun c => d ∣ (2*a*h/q + c)
      ((Finset.range (q-h)).filter fun k => f k = f (k+h)).card ≤ d*C.card) := by
  classical
  intro q a h hq_odd ha hh_pos hh_lt d f C
  have hq_pos : 0 < q := lt_trans hh_pos hh_lt
  have hq2_pos : 0 < q ^ 2 := pow_pos hq_pos 2
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hh_pos
  have hd_h : d ∣ h := Nat.gcd_dvd_left h q
  have hd_q : d ∣ q := Nat.gcd_dvd_right h q
  let S : ℕ → Finset ℕ := fun c =>
    (Finset.range (q - h)).filter fun k => q ∣ (2 * h * k + h ^ 2 + (2 * a * h / q + c))
  have hsub : ((Finset.range (q - h)).filter fun k => f k = f (k + h)) ⊆ C.biUnion S := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hk_range, hfk⟩
    let R₁ : ℕ := (q * k + a) ^ 2 % q ^ 2
    let R₂ : ℕ := q * (2 * a * h % q)
    let c : ℕ := (R₁ + R₂) / q ^ 2
    have hR₁_lt : R₁ < q ^ 2 := Nat.mod_lt _ hq2_pos
    have hR₂_lt : R₂ < q ^ 2 := by
      have hmod : 2 * a * h % q < q := Nat.mod_lt _ hq_pos
      have : q * (2 * a * h % q) < q * q := Nat.mul_lt_mul_of_pos_left hmod hq_pos
      simpa only [sq] using this
    have hc_lt : c < 2 := by
      dsimp only [c]
      rw [Nat.div_lt_iff_lt_mul hq2_pos]
      omega
    have hdiv1 : q ^ 2 * ((q * k + a) ^ 2 / q ^ 2) + R₁ = (q * k + a) ^ 2 :=
      Nat.div_add_mod ((q * k + a) ^ 2) (q ^ 2)
    have hdiv2 : q ^ 2 * (2 * a * h / q) + R₂ = 2 * a * h * q := by
      have hm := Nat.div_add_mod (2 * a * h) q
      dsimp only [R₂]
      calc
        q ^ 2 * (2 * a * h / q) + q * (2 * a * h % q)
            = q * (q * (2 * a * h / q) + 2 * a * h % q) := by ring
        _ = q * (2 * a * h) := by rw [hm]
        _ = 2 * a * h * q := by ring
    have hexpand : (q * (k + h) + a) ^ 2 =
        q ^ 2 * ((q * k + a) ^ 2 / q ^ 2 + (2 * h * k + h ^ 2 + 2 * a * h / q)) + (R₁ + R₂) := by
      have hring : (q * (k + h) + a) ^ 2 =
          (q * k + a) ^ 2 + q ^ 2 * (2 * h * k + h ^ 2) + 2 * a * h * q := by ring
      linarith [hring, hdiv1, hdiv2]
    have hquot : (q * (k + h) + a) ^ 2 / q ^ 2 =
        (q * k + a) ^ 2 / q ^ 2 + (2 * h * k + h ^ 2 + (2 * a * h / q + c)) := by
      rw [hexpand, Nat.mul_add_div hq2_pos]
      dsimp only [c]
      omega
    have hmod_eq : ((q * k + a) ^ 2 / q ^ 2 + (2 * h * k + h ^ 2 + (2 * a * h / q + c))) % q =
        ((q * k + a) ^ 2 / q ^ 2 + 0) % q := by
      rw [add_zero, ← hquot]
      exact hfk.symm
    have hdvd_q : q ∣ (2 * h * k + h ^ 2 + (2 * a * h / q + c)) := by
      have hmeq : (q * k + a) ^ 2 / q ^ 2 + (2 * h * k + h ^ 2 + (2 * a * h / q + c)) ≡
          (q * k + a) ^ 2 / q ^ 2 + 0 [MOD q] := hmod_eq
      have h0 : 2 * h * k + h ^ 2 + (2 * a * h / q + c) ≡ 0 [MOD q] :=
        Nat.ModEq.add_left_cancel' ((q * k + a) ^ 2 / q ^ 2) hmeq
      exact Nat.dvd_of_mod_eq_zero h0
    have hdvd_d : d ∣ (2 * a * h / q + c) := by
      have h1 : d ∣ (2 * h * k + h ^ 2 + (2 * a * h / q + c)) := dvd_trans hd_q hdvd_q
      have h2 : d ∣ (2 * h * k + h ^ 2) := by
        have hfac : 2 * h * k + h ^ 2 = h * (2 * k + h) := by ring
        rw [hfac]
        exact dvd_mul_of_dvd_left hd_h _
      exact (Nat.dvd_add_right h2).mp h1
    refine Finset.mem_biUnion.mpr ⟨c, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc_lt, hdvd_d⟩
    · exact Finset.mem_filter.mpr ⟨hk_range, hdvd_q⟩
  let q' : ℕ := q / d
  let h' : ℕ := h / d
  have hq'_mul : d * q' = q := Nat.mul_div_cancel' hd_q
  have hh'_mul : d * h' = h := Nat.mul_div_cancel' hd_h
  have hq'_pos : 0 < q' := by
    by_contra h0
    have hq'0 : q' = 0 := Nat.eq_zero_of_not_pos h0
    rw [hq'0, mul_zero] at hq'_mul
    exact Nat.ne_of_gt hq_pos hq'_mul.symm
  have hcop_h' : Nat.Coprime h' q' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hq'_odd : Odd q' := by
    rcases hq_odd with ⟨m, hm⟩
    have hnot2 : ¬ 2 ∣ q' := by
      intro h2
      have h2q : 2 ∣ q := dvd_trans h2 ⟨d, by linarith⟩
      rcases h2q with ⟨t, ht⟩
      omega
    exact Nat.odd_iff.mpr (by omega)
  have hcop_2 : Nat.Coprime 2 q' := hq'_odd.coprime_two_left
  have hcop : Nat.Coprime (2 * h') q' := hcop_2.mul_left hcop_h'
  have hScard : ∀ c ∈ C, (S c).card ≤ d := by
    intro c _
    have hmod_same : ∀ k₁ ∈ S c, ∀ k₂ ∈ S c, k₁ % q' = k₂ % q' := by
      have hle_case : ∀ k₁ ∈ S c, ∀ k₂ ∈ S c, k₁ ≤ k₂ → k₁ % q' = k₂ % q' := by
        intro k₁ hk₁ k₂ hk₂ hle
        have h1 : q ∣ (2 * h * k₁ + h ^ 2 + (2 * a * h / q + c)) := (Finset.mem_filter.mp hk₁).2
        have h2 : q ∣ (2 * h * k₂ + h ^ 2 + (2 * a * h / q + c)) := (Finset.mem_filter.mp hk₂).2
        have hsum : (2 * h * k₁ + h ^ 2 + (2 * a * h / q + c)) + 2 * h * (k₂ - k₁) =
            2 * h * k₂ + h ^ 2 + (2 * a * h / q + c) := by
          have : k₁ + (k₂ - k₁) = k₂ := Nat.add_sub_of_le hle
          zify [hle] at *
          linarith
        have hq_diff : q ∣ 2 * h * (k₂ - k₁) := by
          rw [← hsum] at h2
          exact (Nat.dvd_add_right h1).mp h2
        have hq'_diff : q' ∣ 2 * h' * (k₂ - k₁) := by
          have hl : q = d * q' := hq'_mul.symm
          have hr : 2 * h * (k₂ - k₁) = d * (2 * h' * (k₂ - k₁)) := by
            rw [← hh'_mul]; ring
          rw [hl, hr] at hq_diff
          exact Nat.dvd_of_mul_dvd_mul_left hd_pos hq_diff
        have hq'_sub : q' ∣ (k₂ - k₁) := hcop.symm.dvd_of_dvd_mul_left hq'_diff
        have hk₂_eq : k₂ = k₁ + (k₂ - k₁) := (Nat.add_sub_of_le hle).symm
        rw [hk₂_eq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hq'_sub, add_zero, Nat.mod_mod]
      intro k₁ hk₁ k₂ hk₂
      rcases le_total k₁ k₂ with hle | hle
      · exact hle_case k₁ hk₁ k₂ hk₂ hle
      · exact (hle_case k₂ hk₂ k₁ hk₁ hle).symm
    have hle_range : (S c).card ≤ (Finset.range d).card := by
      refine Finset.card_le_card_of_injOn (fun k => k / q') ?_ ?_
      · intro k hk
        have hklt : k < q - h := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        have hkq : k < q' * d := by rw [mul_comm, hq'_mul]; omega
        exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hkq)
      · intro k₁ hk₁ k₂ hk₂ hdiv
        dsimp only at hdiv
        have hmod := hmod_same k₁ hk₁ k₂ hk₂
        have e1 := Nat.div_add_mod k₁ q'
        have e2 := Nat.div_add_mod k₂ q'
        rw [hdiv, hmod] at e1
        omega
    simpa only [Finset.card_range] using hle_range
  calc
    ((Finset.range (q - h)).filter fun k => f k = f (k + h)).card
        ≤ (C.biUnion S).card := Finset.card_le_card hsub
    _ ≤ ∑ c ∈ C, (S c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ C, d := Finset.sum_le_sum hScard
    _ = d * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
