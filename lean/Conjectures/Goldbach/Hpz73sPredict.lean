import Mathlib

private lemma hpz_sq_div (q a k : ℕ) (hq : 0 < q) :
    (q*k+a)^2 / q^2 = k^2 + (2*q*k*a + a^2)/q^2 := by
  have hq2 : 0 < q^2 := pow_pos hq 2
  have hexp : (q*k+a)^2 = q^2*k^2 + (2*q*k*a + a^2) := by ring
  rw [hexp]
  exact Nat.mul_add_div hq2 (k^2) (2*q*k*a + a^2)

private lemma hpz_lt_two (n : ℕ) (h : n < 2) : n = 0 ∨ n = 1 := by omega

private lemma hpz_step (q a h k : ℕ) (hq : 0 < q) :
    (2*q*(k+h)*a + a^2)/q^2 = (2*q*k*a + a^2)/q^2 + 2*a*h/q
    ∨ (2*q*(k+h)*a + a^2)/q^2 = (2*q*k*a + a^2)/q^2 + 2*a*h/q + 1 := by
  have hq2 : 0 < q^2 := pow_pos hq 2
  set s := 2*a*h/q with hs
  set t := 2*a*h % q with ht
  have h2ah : q*s + t = 2*a*h := by
    rw [hs, ht]; exact Nat.div_add_mod (2*a*h) q
  set X := 2*q*k*a + a^2 with hX
  have hY1 : 2*q*(k+h)*a + a^2 = X + q*(2*a*h) := by rw [hX]; ring
  have hY : 2*q*(k+h)*a + a^2 = (X + q*t) + q^2*s := by
    rw [hY1, ← h2ah]; ring
  rw [hY]
  rw [Nat.add_mul_div_left (X + q*t) s hq2]
  have hXsplit : X + q*t = (X % q^2 + q*t) + q^2*(X/q^2) := by
    conv_lhs => rw [← Nat.div_add_mod X (q^2)]
    ring
  rw [hXsplit]
  rw [Nat.add_mul_div_left (X % q^2 + q*t) (X/q^2) hq2]
  set c := (X % q^2 + q*t)/q^2 with hc
  have hc_lt : c < 2 := by
    rw [hc]
    rw [Nat.div_lt_iff_lt_mul hq2]
    have hR : X % q^2 < q^2 := Nat.mod_lt X hq2
    have htq : t < q := by rw [ht]; exact Nat.mod_lt (2*a*h) hq
    have hqt : q*t < q^2 := by
      calc q*t < q*q := Nat.mul_lt_mul_of_pos_left htq hq
        _ = q^2 := by ring
    calc X % q^2 + q*t < q^2 + q^2 := add_lt_add hR hqt
      _ = 2 * q^2 := by ring
  have hc01 : c = 0 ∨ c = 1 := hpz_lt_two c hc_lt
  rcases hc01 with h0 | h1
  · left; rw [h0]; ring
  · right; rw [h1]; ring

private lemma hpz_collision_card (q h B : ℕ) (hq : Odd q) (hh : 0 < h) (hlt : h < q) :
    ((Finset.range (q - h)).filter (fun k => (2*h*k + B) % q = 0)).card ≤ Nat.gcd h q := by
  classical
  set S := (Finset.range (q - h)).filter (fun k => (2*h*k + B) % q = 0) with hS
  set d := Nat.gcd h q with hd
  set q' := q / d with hq'
  set h' := h / d with hh'
  have hqpos : 0 < q := by omega
  have hdpos : 0 < d := by
    rw [hd]; exact Nat.gcd_pos_of_pos_right h hqpos
  have hdq : d ∣ q := by rw [hd]; exact Nat.gcd_dvd_right h q
  have hdh : d ∣ h := by rw [hd]; exact Nat.gcd_dvd_left h q
  have hqmul : q' * d = q := by
    rw [hq']; exact Nat.div_mul_cancel hdq
  have hhmul : h' * d = h := by
    rw [hh']; exact Nat.div_mul_cancel hdh
  have hq'pos : 0 < q' := by
    rcases Nat.eq_zero_or_pos q' with h0 | hpos
    · rw [h0] at hqmul; simp at hqmul; omega
    · exact hpos
  have hcop0 : h'.Coprime q' := by
    have h1 := Nat.coprime_div_gcd_div_gcd (m := h) (n := q) (by rw [← hd]; exact hdpos)
    rw [← hd, ← hh', ← hq'] at h1
    exact h1
  have hoddq' : Odd q' := by
    apply Odd.of_dvd_nat hq
    exact ⟨d, hqmul.symm⟩
  have key : ∀ k1 k2 : ℕ, k1 ∈ S → k2 ∈ S → k1 ≤ k2 → k1 / q' = k2 / q' → k1 = k2 := by
    intro k1 k2 hk1 hk2 hle hquot
    rw [hS] at hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_range] at hk1 hk2
    have hqk1 : q ∣ 2*h*k1 + B := Nat.dvd_of_mod_eq_zero hk1.2
    have hqk2 : q ∣ 2*h*k2 + B := Nat.dvd_of_mod_eq_zero hk2.2
    have hdif : q ∣ 2*h*(k2 - k1) := by
      have hsub := Nat.dvd_sub hqk2 hqk1
      have heq : (2*h*k2 + B) - (2*h*k1 + B) = 2*h*(k2 - k1) := by
        have hkeq : k2 = (k2 - k1) + k1 := (Nat.sub_add_cancel hle).symm
        have h1 : 2*h*k2 + B = 2*h*(k2 - k1) + (2*h*k1 + B) := by
          conv_lhs => rw [hkeq]
          ring
        rw [h1]
        exact Nat.add_sub_cancel (2*h*(k2 - k1)) (2*h*k1 + B)
      rwa [heq] at hsub
    have hdvd : d * q' ∣ d * (2*h'*(k2 - k1)) := by
      have hqd : d * q' = q := by rw [Nat.mul_comm, hqmul]
      have hd2 : d * (2*h'*(k2 - k1)) = 2*h*(k2 - k1) := by
        rw [← hhmul]; ring
      rw [hqd, hd2]; exact hdif
    have hq'd : q' ∣ 2*h'*(k2 - k1) := by
      have h1 := Nat.dvd_div_of_mul_dvd (a := d) (b := q') (c := d * (2*h'*(k2 - k1))) hdvd
      rw [Nat.mul_div_right (2*h'*(k2 - k1)) hdpos] at h1
      exact h1
    have hcopq'h' : q'.Coprime h' := hcop0.symm
    have hcop2 : q'.Coprime 2 := Nat.coprime_two_right.mpr hoddq'
    have hcop2h : q'.Coprime (2*h') := Nat.Coprime.mul_right hcop2 hcopq'h'
    have hq'div : q' ∣ (k2 - k1) :=
      Nat.Coprime.dvd_of_dvd_mul_left hcop2h hq'd
    have hmod : k1 % q' = k2 % q' := by
      obtain ⟨m, hm⟩ := hq'div
      have hk2 : k2 = (k2 - k1) + k1 := (Nat.sub_add_cancel hle).symm
      rw [hk2, hm, Nat.add_mod]
      have hzm : (q'*m) % q' = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right q' m)
      rw [hzm, zero_add, Nat.mod_mod]
    calc k1 = q'*(k1/q') + k1 % q' := (Nat.div_add_mod k1 q').symm
      _ = q'*(k2/q') + k2 % q' := by rw [hquot, hmod]
      _ = k2 := Nat.div_add_mod k2 q'
  have hmaps : Set.MapsTo (fun k : ℕ => k / q') ↑S ↑(Finset.range d) := by
    intro k hk
    simp only [Finset.mem_coe] at hk
    rw [hS] at hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    simp only [Finset.mem_coe, Finset.mem_range]
    rw [Nat.div_lt_iff_lt_mul hq'pos]
    have hkq : k < q := by omega
    have hdq' : d * q' = q := by rw [Nat.mul_comm, hqmul]
    rw [hdq']
    exact hkq
  have hinj : Set.InjOn (fun k : ℕ => k / q') ↑S := by
    intro k1 hk1 k2 hk2 hquot
    simp only [Finset.mem_coe] at hk1 hk2
    rcases le_total k1 k2 with hle | hle
    · exact key k1 k2 hk1 hk2 hle hquot
    · exact (key k2 k1 hk2 hk1 hle hquot.symm).symm
  have hcard := Finset.card_le_card_of_injOn (fun k : ℕ => k / q') hmaps hinj
  rw [Finset.card_range] at hcard
  exact hcard

private lemma hpz_carry : (by
  classical
  exact
    ∀ (q a h : ℕ), Odd q → a < q → 0 < h → h < q →
      let d := Nat.gcd h q
      let f := fun k : ℕ => ((q*k+a)^2 / q^2) % q
      let C := (Finset.range 2).filter fun c => d ∣ (2*a*h/q + c)
      ((Finset.range (q-h)).filter fun k => f k = f (k+h)).card ≤ d*C.card) := by
  classical
  intro q a h hq ha hh hlt
  dsimp only
  have hqpos : 0 < q := by omega
  set d := Nat.gcd h q with hd
  set s := 2*a*h/q with hs
  set t := 2*a*h % q with ht
  set A := (Finset.range (q - h)).filter (fun k : ℕ => ((q*k+a)^2/q^2) % q = ((q*(k+h)+a)^2/q^2) % q) with hA
  set C := (Finset.range 2).filter (fun c : ℕ => d ∣ s + c) with hC
  set S0 := (Finset.range (q-h)).filter (fun k : ℕ => (2*h*k + (h^2+s)) % q = 0) with hS0
  set S1 := (Finset.range (q-h)).filter (fun k : ℕ => (2*h*k + (h^2+s+1)) % q = 0) with hS1
  have hmodadd : ∀ (x Δ : ℕ), (x + Δ) % q = x % q → Δ % q = 0 := by
    intro x Δ h
    have ha : x % q < q := Nat.mod_lt x hqpos
    have hb : Δ % q < q := Nat.mod_lt Δ hqpos
    rw [Nat.add_mod] at h
    by_contra hb0
    have hbpos : 0 < Δ % q := by omega
    by_cases hlt : x % q + Δ % q < q
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have hge : q ≤ x % q + Δ % q := by omega
      have hsub : (x % q + Δ % q) % q = x % q + Δ % q - q := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h; omega
  have hmain : ∀ k : ℕ, k < q - h →
      ((q*k+a)^2/q^2) % q = ((q*(k+h)+a)^2/q^2) % q →
      ((2*h*k + (h^2+s)) % q = 0) ∨ ((2*h*k + (h^2+s+1)) % q = 0) := by
    intro k hklt hcol
    have hdk := hpz_sq_div q a k hqpos
    have hdkh := hpz_sq_div q a (k+h) hqpos
    have hstep := hpz_step q a h k hqpos
    rw [← hs] at hstep
    rw [hdk, hdkh] at hcol
    rcases hstep with hcase | hcase
    · have hn : (k+h)^2 + (2*q*(k+h)*a + a^2)/q^2
          = (k^2 + (2*q*k*a + a^2)/q^2) + (2*h*k + (h^2+s)) := by
        rw [hcase]; ring
      have hmod : ((k^2 + (2*q*k*a + a^2)/q^2) + (2*h*k + (h^2+s))) % q
          = (k^2 + (2*q*k*a + a^2)/q^2) % q := by
        rw [← hn]; exact hcol.symm
      left
      exact hmodadd (k^2 + (2*q*k*a + a^2)/q^2) (2*h*k + (h^2+s)) hmod
    · have hn : (k+h)^2 + (2*q*(k+h)*a + a^2)/q^2
          = (k^2 + (2*q*k*a + a^2)/q^2) + (2*h*k + (h^2+s+1)) := by
        rw [hcase]; ring
      have hmod : ((k^2 + (2*q*k*a + a^2)/q^2) + (2*h*k + (h^2+s+1))) % q
          = (k^2 + (2*q*k*a + a^2)/q^2) % q := by
        rw [← hn]; exact hcol.symm
      right
      exact hmodadd (k^2 + (2*q*k*a + a^2)/q^2) (2*h*k + (h^2+s+1)) hmod
  have hAsub : A ⊆ S0 ∪ S1 := by
    intro k hk
    rw [hA] at hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have hdisj := hmain k hk.1 hk.2
    rw [hS0, hS1]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    rcases hdisj with h0 | h1
    · exact Or.inl ⟨hk.1, h0⟩
    · exact Or.inr ⟨hk.1, h1⟩
  have hA_le_union : A.card ≤ S0.card + S1.card := by
    calc A.card ≤ (S0 ∪ S1).card := Finset.card_le_card hAsub
      _ ≤ S0.card + S1.card := Finset.card_union_le S0 S1
  have hS0_le : S0.card ≤ d := by
    rw [hS0]
    have h1 := hpz_collision_card q h (h^2+s) hq hh hlt
    rw [← hd] at h1
    exact h1
  have hS1_le : S1.card ≤ d := by
    rw [hS1]
    have h1 := hpz_collision_card q h (h^2+s+1) hq hh hlt
    rw [← hd] at h1
    exact h1
  have hS0_empty : ¬ d ∣ s → S0 = ∅ := by
    intro hnd
    rw [hS0]
    apply Finset.filter_false_of_mem
    intro k hk hcond
    have hdq : d ∣ q := by rw [hd]; exact Nat.gcd_dvd_right h q
    have hdh : d ∣ h := by rw [hd]; exact Nat.gcd_dvd_left h q
    have hqZ : q ∣ 2*h*k + (h^2+s) := Nat.dvd_of_mod_eq_zero hcond
    have hdZ : d ∣ 2*h*k + (h^2+s) := Nat.dvd_trans hdq hqZ
    have hdY : d ∣ 2*h*k + h^2 := by
      obtain ⟨c, hc⟩ := hdh
      exact ⟨2*c*k + c*h, by rw [hc]; ring⟩
    have hsub : 2*h*k + (h^2+s) - (2*h*k + h^2) = s := by
      rw [← add_assoc]
      exact Nat.add_sub_cancel_left (2*h*k + h^2) s
    have hds : d ∣ s := by
      have h1 := Nat.dvd_sub hdZ hdY
      rwa [hsub] at h1
    exact hnd hds
  have hS1_empty : ¬ d ∣ (s + 1) → S1 = ∅ := by
    intro hnd
    rw [hS1]
    apply Finset.filter_false_of_mem
    intro k hk hcond
    have hdq : d ∣ q := by rw [hd]; exact Nat.gcd_dvd_right h q
    have hdh : d ∣ h := by rw [hd]; exact Nat.gcd_dvd_left h q
    have hqZ : q ∣ 2*h*k + (h^2+s+1) := Nat.dvd_of_mod_eq_zero hcond
    have hdZ : d ∣ 2*h*k + (h^2+s+1) := Nat.dvd_trans hdq hqZ
    have hdY : d ∣ 2*h*k + h^2 := by
      obtain ⟨c, hc⟩ := hdh
      exact ⟨2*c*k + c*h, by rw [hc]; ring⟩
    have hsub : 2*h*k + (h^2+s+1) - (2*h*k + h^2) = s + 1 := by
      have h1 : 2*h*k + (h^2+s+1) = (2*h*k + h^2) + (s+1) := by ring
      rw [h1]
      exact Nat.add_sub_cancel_left (2*h*k + h^2) (s+1)
    have hds : d ∣ (s + 1) := by
      have h1 := Nat.dvd_sub hdZ hdY
      rwa [hsub] at h1
    exact hnd hds
  by_cases h0 : d ∣ s <;> by_cases h1 : d ∣ (s + 1)
  · have hCc : C.card = 2 := by
      rw [hC]
      have hf : (Finset.range 2).filter (fun c : ℕ => d ∣ s + c) = Finset.range 2 := by
        apply Finset.filter_true_of_mem
        intro c hc
        simp only [Finset.mem_range] at hc
        have hc01 : c = 0 ∨ c = 1 := by omega
        rcases hc01 with rfl | rfl
        · simpa using h0
        · simpa using h1
      rw [hf, Finset.card_range]
    rw [hCc]
    calc A.card ≤ S0.card + S1.card := hA_le_union
      _ ≤ d + d := add_le_add hS0_le hS1_le
      _ = d * 2 := by ring
  · have hS1e : S1 = ∅ := hS1_empty h1
    have hCc : C.card = 1 := by
      rw [hC]
      have hf : (Finset.range 2).filter (fun c : ℕ => d ∣ s + c) = {0} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hc, hdvd⟩
          have hc01 : c = 0 ∨ c = 1 := by omega
          rcases hc01 with rfl | rfl
          · rfl
          · exact absurd (by simpa using hdvd) h1
        · rintro rfl
          exact ⟨by omega, by simpa using h0⟩
      rw [hf, Finset.card_singleton]
    rw [hCc]
    calc A.card ≤ S0.card + S1.card := hA_le_union
      _ = S0.card := by rw [hS1e, Finset.card_empty, add_zero]
      _ ≤ d := hS0_le
      _ = d * 1 := by ring
  · have hS0e : S0 = ∅ := hS0_empty h0
    have hCc : C.card = 1 := by
      rw [hC]
      have hf : (Finset.range 2).filter (fun c : ℕ => d ∣ s + c) = {1} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hc, hdvd⟩
          have hc01 : c = 0 ∨ c = 1 := by omega
          rcases hc01 with rfl | rfl
          · exact absurd (by simpa using hdvd) h0
          · rfl
        · rintro rfl
          exact ⟨by omega, by simpa using h1⟩
      rw [hf, Finset.card_singleton]
    rw [hCc]
    calc A.card ≤ S0.card + S1.card := hA_le_union
      _ = S1.card := by rw [hS0e, Finset.card_empty, zero_add]
      _ ≤ d := hS1_le
      _ = d * 1 := by ring
  · have hS0e : S0 = ∅ := hS0_empty h0
    have hS1e : S1 = ∅ := hS1_empty h1
    have hCc : C.card = 0 := by
      rw [hC]
      have hf : (Finset.range 2).filter (fun c : ℕ => d ∣ s + c) = ∅ := by
        apply Finset.filter_false_of_mem
        intro c hc
        simp only [Finset.mem_range] at hc
        have hc01 : c = 0 ∨ c = 1 := by omega
        rcases hc01 with rfl | rfl
        · intro hdvd; exact h0 (by simpa using hdvd)
        · intro hdvd; exact h1 (by simpa using hdvd)
      rw [hf, Finset.card_empty]
    rw [hCc]
    calc A.card ≤ S0.card + S1.card := hA_le_union
      _ = 0 := by rw [hS0e, hS1e, Finset.card_empty, add_zero]
      _ = d * 0 := by ring

private lemma hpz_rows : (by
  classical
  exact
    ∀ (p e h : ℕ), Nat.Prime p → Odd p → 0 < e →
      let q := p^e
      0 < h → h < q →
      let d := Nat.gcd h q
      d * (∑ a ∈ Finset.range q, ((Finset.range 2).filter fun c => d ∣ (2*a*h/q + c)).card) = 2*q) := by
  intro p e h hp ho e0 q hpos hlt d
  have hq_eq : q = p ^ e := rfl
  have hd_eq : d = Nat.gcd h q := rfl
  have hp_pos : 0 < p := hp.pos
  have hq_pos : 0 < q := by rw [hq_eq]; exact Nat.pow_pos hp_pos
  have hd_pos : 0 < d := by rw [hd_eq]; exact Nat.gcd_pos_of_pos_left q hpos
  have hd_dvd_h : d ∣ h := by rw [hd_eq]; exact Nat.gcd_dvd_left h q
  have hd_dvd_q : d ∣ q := by rw [hd_eq]; exact Nat.gcd_dvd_right h q
  set H := h / d with hH_def
  set Q := q / d with hQ_def
  have hh_eq : d * H = h := by rw [hH_def]; exact Nat.mul_div_cancel' hd_dvd_h
  have hq_eq2 : d * Q = q := by rw [hQ_def]; exact Nat.mul_div_cancel' hd_dvd_q
  have hQ_pos : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with hQ0 | hQp
    · rw [hQ0, mul_zero] at hq_eq2
      exact absurd hq_eq2.symm (Nat.ne_of_gt hq_pos)
    · exact hQp
  have hd_lt_q : d < q := by
    have hle : d ≤ q := Nat.le_of_dvd hq_pos hd_dvd_q
    rcases lt_or_eq_of_le hle with hlt' | heq'
    · exact hlt'
    · exfalso
      have hq_dvd_h : q ∣ h := by rw [← heq']; exact hd_dvd_h
      have hge : q ≤ h := Nat.le_of_dvd hpos hq_dvd_h
      omega
  have hcop_HQ : Nat.Coprime H Q := by
    have hraw := Nat.coprime_div_gcd_div_gcd (m := h) (n := q) (by rw [← hd_eq]; exact hd_pos)
    rw [hH_def, hQ_def, hd_eq]
    exact hraw
  have hd_dvd_pow : d ∣ p ^ e := by rw [← hq_eq]; exact hd_dvd_q
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hd_dvd_pow
  have hk_lt : k < e := by
    rcases lt_or_eq_of_le hk_le with h | h
    · exact h
    · exfalso
      have hdq : d = q := by rw [hk_eq, h, ← hq_eq]
      rw [hdq] at hd_lt_q
      exact Nat.lt_irrefl q hd_lt_q
  have hQ_eq_pow : Q = p ^ (e - k) := by
    have h1 : p ^ e = p ^ k * p ^ (e - k) := by
      have hke : k + (e - k) = e := by omega
      rw [← Nat.pow_add, hke]
    have h2 : p ^ k * Q = p ^ k * p ^ (e - k) := by
      calc p ^ k * Q = d * Q := by rw [hk_eq]
        _ = q := hq_eq2
        _ = p ^ e := hq_eq
        _ = p ^ k * p ^ (e - k) := h1
    exact Nat.mul_left_cancel (Nat.pow_pos hp_pos) h2
  have hp_dvd_Q : p ∣ Q := by
    rw [hQ_eq_pow]
    have hposk : 0 < e - k := by omega
    have hexp : e - k = 1 + (e - k - 1) := by omega
    rw [hexp, Nat.pow_add]
    simp
  have hp_not_dvd_H : ¬ p ∣ H := by
    intro hpH
    have hpdvd : p ∣ Nat.gcd H Q := Nat.dvd_gcd hpH hp_dvd_Q
    have hcop : Nat.gcd H Q = 1 := (Nat.coprime_iff_gcd_eq_one).mp hcop_HQ
    rw [hcop] at hpdvd
    have hle : p ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hpdvd
    have h2 : 2 ≤ p := hp.two_le
    omega
  have hH_cop_d : Nat.Coprime H d := by
    rw [hk_eq]
    rcases Nat.eq_zero_or_pos k with hk0 | hkp
    · rw [hk0, pow_zero]; exact Nat.coprime_one_right H
    · rw [Nat.coprime_pow_right_iff hkp]
      exact ((hp.coprime_iff_not_dvd).mpr hp_not_dvd_H).symm
  have hq_odd : Odd q := by rw [hq_eq]; exact ho.pow
  have hd_odd : Odd d := Odd.of_dvd_nat hq_odd hd_dvd_q
  have hcop_2H_d : Nat.Coprime (2 * H) d :=
    Nat.Coprime.mul_left (Nat.coprime_two_left.mpr hd_odd) hH_cop_d
  have hgcd_d_2H : Nat.gcd d (2 * H) = 1 := (Nat.coprime_iff_gcd_eq_one).mp hcop_2H_d.symm
  have floor_eq : ∀ (j a0 : ℕ), a0 < Q →
      2 * (j * Q + a0) * h / q = 2 * j * H + 2 * a0 * H / Q := by
    intro j a0 ha0
    have step1 : 2 * (j * Q + a0) * h / q = 2 * (j * Q + a0) * H / Q := by
      rw [← hh_eq, ← hq_eq2]
      have harg : 2 * (j * Q + a0) * (d * H) = d * (2 * (j * Q + a0) * H) := by ring
      rw [harg]
      exact Nat.mul_div_mul_left (2 * (j * Q + a0) * H) Q hd_pos
    have step2 : 2 * (j * Q + a0) * H / Q = 2 * j * H + 2 * a0 * H / Q := by
      have hsplit : 2 * (j * Q + a0) * H = 2 * a0 * H + Q * (2 * j * H) := by ring
      rw [hsplit, Nat.add_mul_div_left (2 * a0 * H) (2 * j * H) hQ_pos]
      exact add_comm _ _
    exact step1.trans step2
  have exists_j : ∀ (a0 c : ℕ), a0 < Q → c < 2 →
      ∃ j, j < d ∧ d ∣ 2 * j * H + 2 * a0 * H / Q + c := by
    intro a0 c ha0 hc
    set m := 2 * a0 * H / Q + c with hm_def
    set r := d - m % d with hr_def
    obtain ⟨j, hjlt, hjmod⟩ :=
      Nat.exists_mul_mod_eq_of_coprime (k := d) (n := 2 * H) r hcop_2H_d (Nat.ne_of_gt hd_pos)
    refine ⟨j, hjlt, ?_⟩
    have hm := Nat.div_add_mod m d
    have hlt := Nat.mod_lt m hd_pos
    have hrm : d ∣ r + m := by
      rw [hr_def]
      rcases Nat.eq_zero_or_pos (m % d) with h0 | hpos
      · have hm_eq : m = d * (m / d) := by
          have hh := hm
          rw [h0, add_zero] at hh
          exact hh.symm
        have hr_eq : d - m % d = d := by rw [h0, Nat.sub_zero]
        rw [hr_eq, hm_eq]
        exact dvd_add (dvd_refl d) (Nat.dvd_mul_right d (m / d))
      · have hm' : m = d * (m / d) + m % d := hm.symm
        have hsplit : (d - m % d) + m = d + d * (m / d) := by
          calc (d - m % d) + m
              = (d - m % d) + (d * (m / d) + m % d) := by nth_rw 2 [hm']
            _ = (d - m % d) + (m % d + d * (m / d)) := by
                rw [add_comm (d * (m / d)) (m % d)]
            _ = ((d - m % d) + m % d) + d * (m / d) := by rw [add_assoc]
            _ = d + d * (m / d) := by
                rw [Nat.sub_add_cancel (Nat.le_of_lt hlt)]
        rw [hsplit]
        exact dvd_add (dvd_refl d) (Nat.dvd_mul_right d (m / d))
    have hmod1 : 2 * j * H ≡ r [MOD d] := by
      have h' : (2 * H) * j = 2 * j * H := by ring
      show (2 * j * H) % d = r % d
      rw [← h']
      exact hjmod
    have hmod2 : 2 * j * H + m ≡ r + m [MOD d] := hmod1.add_right m
    have hmod3 : r + m ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hrm
    have goal_eq : 2 * j * H + 2 * a0 * H / Q + c = 2 * j * H + m := by
      rw [hm_def]; ring
    rw [goal_eq]
    exact Nat.modEq_zero_iff_dvd.mp (hmod2.trans hmod3)
  have unique_j : ∀ (a0 c j1 j2 : ℕ), a0 < Q → c < 2 → j1 < d → j2 < d →
      d ∣ 2 * j1 * H + 2 * a0 * H / Q + c →
      d ∣ 2 * j2 * H + 2 * a0 * H / Q + c → j1 = j2 := by
    intro a0 c j1 j2 ha0 hc hj1 hj2 h1 h2
    have e1 : (2 * j1 * H + 2 * a0 * H / Q) + c ≡ 0 [MOD d] :=
      Nat.modEq_zero_iff_dvd.mpr h1
    have e2 : (2 * j2 * H + 2 * a0 * H / Q) + c ≡ 0 [MOD d] :=
      Nat.modEq_zero_iff_dvd.mpr h2
    have e3 : 2 * j1 * H + 2 * a0 * H / Q ≡ 2 * j2 * H + 2 * a0 * H / Q [MOD d] :=
      Nat.ModEq.add_right_cancel' c (e1.trans e2.symm)
    have e4 : 2 * j1 * H ≡ 2 * j2 * H [MOD d] :=
      Nat.ModEq.add_right_cancel' (2 * a0 * H / Q) e3
    have e5 : (2 * H) * j1 ≡ (2 * H) * j2 [MOD d] := by
      rw [show (2 * H) * j1 = 2 * j1 * H by ring,
        show (2 * H) * j2 = 2 * j2 * H by ring]
      exact e4
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_left_of_coprime hgcd_d_2H e5) hj1 hj2
  let jf : ℕ → ℕ → ℕ := fun a0 c =>
    if h : ∃ j, j < d ∧ d ∣ 2 * j * H + 2 * a0 * H / Q + c then h.choose else 0
  have jf_spec : ∀ (a0 c : ℕ), a0 < Q → c < 2 →
      jf a0 c < d ∧ d ∣ 2 * jf a0 c * H + 2 * a0 * H / Q + c := by
    intro a0 c ha0 hc
    have hex := exists_j a0 c ha0 hc
    have hval : jf a0 c = hex.choose := by
      dsimp only [jf]
      exact dite_eq_left hex
    rw [hval]
    exact hex.choose_spec
  have hS : (((Finset.range q) ×ˢ (Finset.range 2)).filter
      (fun p => d ∣ (2 * p.1 * h / q + p.2))).card
      = ∑ a ∈ Finset.range q,
          ((Finset.range 2).filter fun c => d ∣ (2 * a * h / q + c)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    simp_rw [Finset.card_filter]
  have hcardR : ((Finset.range Q) ×ˢ (Finset.range 2)).card = 2 * Q := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range, mul_comm]
  have hcard : (((Finset.range q) ×ˢ (Finset.range 2)).filter
      (fun p => d ∣ (2 * p.1 * h / q + p.2))).card = 2 * Q := by
    rw [← hcardR]
    refine Finset.card_bij'
      (s := ((Finset.range q) ×ˢ (Finset.range 2)).filter
        (fun p => d ∣ (2 * p.1 * h / q + p.2)))
      (t := (Finset.range Q) ×ˢ (Finset.range 2))
      (fun p hp => (p.1 % Q, p.2))
      (fun b hb => (jf b.1 b.2 * Q + b.1, b.2)) ?_ ?_ ?_ ?_
    · intro p hp
      have hpmem := Finset.mem_filter.mp hp
      have hprod := Finset.mem_product.mp hpmem.1
      have hp2 := Finset.mem_range.mp hprod.2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt p.1 hQ_pos), Finset.mem_range.mpr hp2⟩
    · intro b hb
      have hprod := Finset.mem_product.mp hb
      have hb1 := Finset.mem_range.mp hprod.1
      have hb2 := Finset.mem_range.mp hprod.2
      have hspec := jf_spec b.1 b.2 hb1 hb2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr hb2⟩, ?_⟩
      · calc jf b.1 b.2 * Q + b.1
            < jf b.1 b.2 * Q + Q := Nat.add_lt_add_left hb1 _
          _ = (jf b.1 b.2 + 1) * Q := by ring
          _ ≤ d * Q := Nat.mul_le_mul_right Q (Nat.succ_le_of_lt hspec.1)
          _ = q := hq_eq2
      · rw [floor_eq (jf b.1 b.2) b.1 hb1]
        exact hspec.2
    · intro p hp
      obtain ⟨a, c⟩ := p
      have hpmem := Finset.mem_filter.mp hp
      have hprod := Finset.mem_product.mp hpmem.1
      have hp1 := Finset.mem_range.mp hprod.1
      have hp2 := Finset.mem_range.mp hprod.2
      have hpP := hpmem.2
      have ha_eq : a / Q * Q + a % Q = a := Nat.div_add_mod' a Q
      have hjlt : a / Q < d := by
        apply Nat.div_lt_of_lt_mul
        rw [mul_comm Q d, hq_eq2]
        exact hp1
      have ha0lt : a % Q < Q := Nat.mod_lt a hQ_pos
      have hP' : d ∣ 2 * (a / Q * Q + a % Q) * h / q + c := by
        rw [ha_eq]; exact hpP
      have hP'' : d ∣ 2 * (a / Q) * H + 2 * (a % Q) * H / Q + c := by
        rw [floor_eq (a / Q) (a % Q) ha0lt] at hP'
        exact hP'
      have hspec := jf_spec (a % Q) c ha0lt hp2
      have hjf_eq : jf (a % Q) c = a / Q :=
        unique_j (a % Q) c (jf (a % Q) c) (a / Q) ha0lt hp2 hspec.1 hjlt hspec.2 hP''
      refine Prod.ext ?_ rfl
      show jf (a % Q) c * Q + a % Q = a
      rw [hjf_eq, ha_eq]
    · intro b hb
      obtain ⟨a0, c⟩ := b
      have hprod := Finset.mem_product.mp hb
      have hb1 := Finset.mem_range.mp hprod.1
      have hb2 := Finset.mem_range.mp hprod.2
      refine Prod.ext ?_ rfl
      show (jf a0 c * Q + a0) % Q = a0
      rw [add_comm (jf a0 c * Q) a0, mul_comm (jf a0 c) Q,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb1]
  rw [← hS, hcard, ← hq_eq2]
  ring

private lemma hpz_sq_fiber_sum (q : ℕ) (g : ℕ → ℕ) (hg : ∀ k, g k < q) :
    ∑ x ∈ Finset.range q, ((Finset.range q).filter (fun k => g k = x)).card ^ 2
      = ((Finset.range q ×ˢ Finset.range q).filter (fun p => g p.1 = g p.2)).card := by
  classical
  set S := Finset.range q with hS
  let g2 : ℕ × ℕ → ℕ := fun p => if g p.1 = g p.2 then g p.1 else q
  have hL : ∀ x ∈ S, (S ×ˢ S).filter (fun p => g2 p = x)
      = ((S.filter (fun k => g k = x)) ×ˢ (S.filter (fun k => g k = x))) := by
    intro x hx
    have hxlt : x < q := by rw [hS] at hx; simpa using hx
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, g2]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases heq : g p.1 = g p.2
      · rw [if_pos heq] at h3
        exact ⟨⟨h1, h3⟩, ⟨h2, by rw [← heq]; exact h3⟩⟩
      · rw [if_neg heq] at h3
        omega
    · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
      exact ⟨⟨h1, h2⟩, by rw [if_pos (h3.trans h4.symm), h3]⟩
  have hR : (S ×ˢ S).filter (fun p => g2 p ∈ S)
      = (S ×ˢ S).filter (fun p => g p.1 = g p.2) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_cases heq : g p.1 = g p.2
      · exact heq
      · exfalso
        have hq2 : g2 p = q := by dsimp only [g2]; rw [if_neg heq]
        rw [hq2] at h2
        rw [hS] at h2
        simp only [Finset.mem_range] at h2
        omega
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [hS]
      simp only [Finset.mem_range]
      dsimp only [g2]
      rw [if_pos h2]
      exact hg p.1
  have hsum := Finset.sum_card_fiberwise_eq_card_filter (s := S ×ˢ S) (t := S) (g := g2)
  rw [hR] at hsum
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [hL x hx, Finset.card_product, sq]

private lemma hpz_eq_pairs_card (q : ℕ) (g : ℕ → ℕ) :
    ((Finset.range q ×ˢ Finset.range q).filter (fun p => g p.1 = g p.2)).card
      = q + 2 * ((Finset.range q ×ˢ Finset.range q).filter (fun p => p.1 < p.2 ∧ g p.1 = g p.2)).card := by
  classical
  set S := Finset.range q with hS
  set E := (S ×ˢ S).filter (fun p : ℕ × ℕ => g p.1 = g p.2) with hE
  set U := (S ×ˢ S).filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ g p.1 = g p.2) with hU
  set V := (S ×ˢ S).filter (fun p : ℕ × ℕ => p.2 < p.1 ∧ g p.1 = g p.2) with hV
  set D := (S ×ˢ S).filter (fun p : ℕ × ℕ => p.1 = p.2) with hD
  have hDcard : D.card = q := by
    have hDeq : D = S.image (fun k => (k, k)) := by
      ext p
      rw [hD]
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨p.1, h1, by ext <;> simp [h3]⟩
      · rintro ⟨k, hk, hkp⟩
        rw [← hkp]
        exact ⟨⟨hk, hk⟩, rfl⟩
    rw [hDeq, Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg Prod.fst h),
      hS, Finset.card_range]
  have hVU : V.card = U.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      rw [hV] at hp
      rw [hU]
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, hp.2.2.symm⟩
    · intro p1 hp1 p2 hp2 h
      exact Prod.ext (by simpa using congrArg Prod.snd h) (by simpa using congrArg Prod.fst h)
    · intro b hb
      obtain ⟨b1, b2⟩ := b
      rw [hU] at hb
      simp only [Finset.mem_filter, Finset.mem_product] at hb
      refine ⟨(b2, b1), ?_, rfl⟩
      rw [hV]
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hb.1.2, hb.1.1⟩, hb.2.1, hb.2.2.symm⟩
  have hEunion : E = D ∪ (U ∪ V) := by
    ext p
    rw [hE, hD, hU, hV]
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · exact Or.inr (Or.inl ⟨h1, hlt, h2⟩)
      · exact Or.inl ⟨h1, heq⟩
      · exact Or.inr (Or.inr ⟨h1, hgt, h2⟩)
    · rintro (⟨h1, h2⟩ | (⟨h1, h2⟩ | ⟨h1, h2⟩))
      · exact ⟨h1, by rw [h2]⟩
      · exact ⟨h1, h2.2⟩
      · exact ⟨h1, h2.2⟩
  have hdisj1 : Disjoint D (U ∪ V) := by
    rw [Finset.disjoint_left]
    intro p hpD hpUV
    rw [hD] at hpD
    simp only [Finset.mem_filter, Finset.mem_product] at hpD
    rw [hU, hV] at hpUV
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product] at hpUV
    rcases hpUV with h | h <;> omega
  have hdisj2 : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro p hpU hpV
    rw [hU] at hpU
    rw [hV] at hpV
    simp only [Finset.mem_filter, Finset.mem_product] at hpU hpV
    omega
  have hEcard : E.card = D.card + U.card + V.card := by
    rw [hEunion, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2]
    ring
  rw [hEcard, hDcard, hVU]
  ring

private lemma hpz_unordered_card (q : ℕ) (g : ℕ → ℕ) :
    ((Finset.range q ×ˢ Finset.range q).filter (fun p => p.1 < p.2 ∧ g p.1 = g p.2)).card
      = ∑ d ∈ Finset.range (q - 1),
          ((Finset.range (q - 1 - d)).filter (fun k => g k = g (k + d + 1))).card := by
  classical
  set S := Finset.range q with hS
  set T := (S ×ˢ S).filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ g p.1 = g p.2) with hT
  let π : ℕ × ℕ → ℕ := fun p => p.2 - p.1 - 1
  have hmap : (T : Set (ℕ × ℕ)).MapsTo π (Finset.range (q - 1)) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpS := Finset.mem_product.mp hp'.1
    have h1 : p.1 < q := by rw [hS] at hpS; simpa using hpS.1
    have h2 : p.2 < q := by rw [hS] at hpS; simpa using hpS.2
    have hlt : p.1 < p.2 := hp'.2.1
    simp only [Finset.mem_coe, Finset.mem_range]
    show p.2 - p.1 - 1 < q - 1
    omega
  have hcard := Finset.card_eq_sum_card_fiberwise (f := π) (s := T) (t := Finset.range (q - 1)) hmap
  rw [hcard]
  apply Finset.sum_congr rfl
  intro d hd
  have hdlt : d < q - 1 := by simpa using hd
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    have hpF := Finset.mem_filter.mp hp
    have hpT := Finset.mem_filter.mp hpF.1
    have hpS := Finset.mem_product.mp hpT.1
    have h1 : p.1 < q := by rw [hS] at hpS; simpa using hpS.1
    have h2 : p.2 < q := by rw [hS] at hpS; simpa using hpS.2
    have hlt : p.1 < p.2 := hpT.2.1
    have heq : g p.1 = g p.2 := hpT.2.2
    have hpi : π p = d := hpF.2
    have hpeq : p.2 = p.1 + d + 1 := by
      have hpi' : p.2 - p.1 - 1 = d := hpi
      omega
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · omega
    · rw [← hpeq]; exact heq
  · intro p1 hp1 p2 hp2 h
    have hpT1 := Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1
    have hpT2 := Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1
    have hpi1 : π p1 = d := (Finset.mem_filter.mp hp1).2
    have hpi2 : π p2 = d := (Finset.mem_filter.mp hp2).2
    have hlt1 : p1.1 < p1.2 := hpT1.2.1
    have hlt2 : p2.1 < p2.2 := hpT2.2.1
    have hpi1' : p1.2 - p1.1 - 1 = d := hpi1
    have hpi2' : p2.2 - p2.1 - 1 = d := hpi2
    have heq1 : p1.2 = p1.1 + d + 1 := by omega
    have heq2 : p2.2 = p2.1 + d + 1 := by omega
    have h1 : p1.1 = p2.1 := h
    exact Prod.ext h1 (by rw [heq1, heq2, h1])
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have hk1 : k < q - 1 - d := hk.1
    have hkc : g k = g (k + d + 1) := hk.2
    have hkq : k < q := by omega
    have hk2q : k + d + 1 < q := by omega
    have hmemS : k ∈ S ∧ k + d + 1 ∈ S := by
      constructor
      · rw [hS]; simpa using hkq
      · rw [hS]; simpa using hk2q
    have hmemT : (k, k + d + 1) ∈ T := by
      rw [hT]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hmemS, by omega, hkc⟩
    have hmem : (k, k + d + 1) ∈ T.filter (fun p => π p = d) := by
      exact Finset.mem_filter.mpr ⟨hmemT, by dsimp only [π]; omega⟩
    exact ⟨(k, k + d + 1), hmem, rfl⟩

theorem Conjectures.Goldbach.Hpz73sPredict : (by
  classical
  exact
    ∀ (p e m : ℕ), Nat.Prime p → Odd p → 0 < e →
      let q := p^e
      m ≤ q → ∀ A : ℕ → Finset ℕ,
        (∀ a < q, A a ⊆ Finset.range q ∧ (A a).card = m) →
        let H := ∑ a ∈ Finset.range q, ((Finset.range q).filter fun k =>
          ((q*k+a)^2 / q^2) % q ∈ A a).card
        (Nat.dist H (q*m))^2 ≤ 4*q*(q-1)*m*(q-m)) := by
  classical
  intro p e m hp ho he
  dsimp only
  set q := p ^ e with hq_def
  have hp_pos : 0 < p := hp.pos
  have hq_pos : 0 < q := by rw [hq_def]; exact Nat.pow_pos hp_pos
  have hq_odd : Odd q := by rw [hq_def]; exact ho.pow
  have hqQ : (q : ℚ) ≠ 0 := by
    have hpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq_pos
    exact ne_of_gt hpos
  intro hm A hA
  set S := Finset.range q with hS
  let f : ℕ → ℕ → ℕ := fun a k => ((q*k+a)^2 / q^2) % q
  let n : ℕ → ℕ → ℕ := fun a x => (S.filter (fun k => f a k = x)).card
  change (Nat.dist (∑ a ∈ S, (S.filter fun k => f a k ∈ A a).card) (q*m))^2
      ≤ 4*q*(q-1)*m*(q-m)
  set Hs : ℕ := ∑ a ∈ S, (S.filter fun k => f a k ∈ A a).card with hHs
  have hfS : ∀ a k, f a k ∈ S := by
    intro a k
    rw [hS]
    exact Finset.mem_range.mpr (Nat.mod_lt _ hq_pos)
  have hflt : ∀ a k, f a k < q := by
    intro a k
    have h := hfS a k
    rw [hS] at h
    simpa using h
  have hfiber : ∀ a, ∑ x ∈ S, n a x = q := by
    intro a
    have hmap : (S : Set ℕ).MapsTo (fun k => f a k) S := by
      intro k hk
      exact hfS a k
    have h := Finset.card_eq_sum_card_fiberwise (f := fun k => f a k) (s := S) (t := S) hmap
    rw [hS, Finset.card_range] at h
    simpa [n] using h.symm
  have hH : Hs = ∑ a ∈ S, ∑ x ∈ A a, n a x := by
    rw [hHs]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.card_filter]
    dsimp only [n]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_ite_eq]
  have hBrow : ∀ a ∈ S, ∑ x ∈ S, ((n a x : ℤ) - 1) ^ 2
      = 2 * (((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ f a p.1 = f a p.2)).card : ℤ) := by
    intro a ha
    have h2 : ∑ x ∈ S, (n a x) ^ 2 = ((S ×ˢ S).filter (fun p => f a p.1 = f a p.2)).card := by
      have h0 := hpz_sq_fiber_sum q (f a) (hflt a)
      simpa [n, hS] using h0
    have h1 : ((S ×ˢ S).filter (fun p => f a p.1 = f a p.2)).card
        = q + 2 * ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ f a p.1 = f a p.2)).card := by
      have h0 := hpz_eq_pairs_card q (f a)
      simpa [hS] using h0
    have hlin : ∑ x ∈ S, ((n a x : ℤ) - 1) ^ 2
        = (∑ x ∈ S, (n a x : ℤ) ^ 2) - 2 * (∑ x ∈ S, (n a x : ℤ)) + (q : ℤ) := by
      have hterm : ∀ x, ((n a x : ℤ) - 1) ^ 2 = (n a x : ℤ) ^ 2 - 2 * (n a x : ℤ) + 1 := by
        intro x; ring
      simp only [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [Finset.sum_const, hS, Finset.card_range, nsmul_eq_mul, mul_one]
    have hsum_n : (∑ x ∈ S, (n a x : ℤ)) = (q : ℤ) := by
      rw [← Nat.cast_sum, hfiber a]
    have h2z : (∑ x ∈ S, (n a x : ℤ) ^ 2)
        = (((S ×ˢ S).filter (fun p => f a p.1 = f a p.2)).card : ℤ) := by
      simp only [← Nat.cast_pow]
      rw [← Nat.cast_sum, h2]
    rw [hlin, h2z, hsum_n]
    have h3 : (((S ×ˢ S).filter (fun p => f a p.1 = f a p.2)).card : ℤ)
        = (q : ℤ) + 2 * (((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ f a p.1 = f a p.2)).card : ℤ) := by
      rw [h1]; push_cast; ring
    rw [h3]; ring
  have hB2 : ∑ a ∈ S, ∑ x ∈ S, ((n a x : ℤ) - 1) ^ 2 ≤ ((4 * q * (q - 1) : ℕ) : ℤ) := by
    have hUnat : ∑ a ∈ S, ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ f a p.1 = f a p.2)).card ≤ 2*q*(q-1) := by
      have hstep : ∀ d ∈ Finset.range (q - 1),
          ∑ a ∈ S, ((Finset.range (q - 1 - d)).filter (fun k => f a k = f a (k + d + 1))).card ≤ 2*q := by
        intro d hd
        have hdlt : d < q - 1 := by simpa using hd
        have hhpos : 0 < d + 1 := by omega
        have hhlt : d + 1 < q := by omega
        have hrowbound : ∀ a ∈ S, ((Finset.range (q - 1 - d)).filter (fun k => f a k = f a (k + d + 1))).card
            ≤ Nat.gcd (d + 1) q * ((Finset.range 2).filter (fun c => Nat.gcd (d + 1) q ∣ (2*a*(d + 1)/q + c))).card := by
          intro a ha
          have ha' : a < q := by rw [hS] at ha; simpa using ha
          have hc := hpz_carry q a (d + 1) hq_odd ha' hhpos hhlt
          dsimp only at hc
          have hqsub : q - 1 - d = q - (d + 1) := by omega
          have hkadd : ∀ k : ℕ, k + d + 1 = k + (d + 1) := by intro k; omega
          rw [hqsub]
          simpa [f, hkadd] using hc
        have hsumcarry : ∑ a ∈ S, ((Finset.range (q - 1 - d)).filter (fun k => f a k = f a (k + d + 1))).card
            ≤ ∑ a ∈ S, Nat.gcd (d + 1) q * ((Finset.range 2).filter (fun c => Nat.gcd (d + 1) q ∣ (2*a*(d + 1)/q + c))).card :=
          Finset.sum_le_sum hrowbound
        have hrows := hpz_rows p e (d + 1) hp ho he hhpos (by rw [← hq_def]; exact hhlt)
        dsimp only at hrows
        rw [← hq_def] at hrows
        calc ∑ a ∈ S, ((Finset.range (q - 1 - d)).filter (fun k => f a k = f a (k + d + 1))).card
            ≤ ∑ a ∈ S, Nat.gcd (d + 1) q * ((Finset.range 2).filter (fun c => Nat.gcd (d + 1) q ∣ (2*a*(d + 1)/q + c))).card := hsumcarry
          _ = Nat.gcd (d + 1) q * ∑ a ∈ S, ((Finset.range 2).filter (fun c => Nat.gcd (d + 1) q ∣ (2*a*(d + 1)/q + c))).card := by rw [Finset.mul_sum]
          _ = 2*q := by rw [hS]; exact hrows
      calc ∑ a ∈ S, ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ f a p.1 = f a p.2)).card
          = ∑ a ∈ S, ∑ d ∈ Finset.range (q - 1), ((Finset.range (q - 1 - d)).filter (fun k => f a k = f a (k + d + 1))).card := by
            apply Finset.sum_congr rfl
            intro a ha
            have h0 := hpz_unordered_card q (f a)
            simpa [hS] using h0
        _ = ∑ d ∈ Finset.range (q - 1), ∑ a ∈ S, ((Finset.range (q - 1 - d)).filter (fun k => f a k = f a (k + d + 1))).card := by
            rw [Finset.sum_comm]
        _ ≤ ∑ d ∈ Finset.range (q - 1), 2*q := Finset.sum_le_sum hstep
        _ = 2*q*(q-1) := by
            simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
            ring
    calc ∑ a ∈ S, ∑ x ∈ S, ((n a x : ℤ) - 1) ^ 2
        = 2 * ∑ a ∈ S, (((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ f a p.1 = f a p.2)).card : ℤ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a ha
          rw [hBrow a ha]
      _ ≤ 2 * ((2*q*(q-1) : ℕ) : ℤ) := by
          have h : ∑ a ∈ S, (((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ f a p.1 = f a p.2)).card : ℤ)
              ≤ ((2*q*(q-1) : ℕ) : ℤ) := by
            rw [← Nat.cast_sum]
            exact_mod_cast hUnat
          have h2 := mul_le_mul_of_nonneg_left h (show (0:ℤ) ≤ 2 by norm_num)
          exact h2
      _ = ((4 * q * (q - 1) : ℕ) : ℤ) := by push_cast; ring
  let P : ℕ → ℕ → ℚ := fun a x => (if x ∈ A a then (1:ℚ) else 0) - (m:ℚ)/(q:ℚ)
  let Bc : ℕ → ℕ → ℚ := fun a x => (n a x : ℚ) - 1
  have hBzeroQ : ∀ a ∈ S, ∑ x ∈ S, Bc a x = 0 := by
    intro a ha
    have h2 : (∑ x ∈ S, (n a x : ℚ)) = (q:ℚ) := by
      rw [← Nat.cast_sum, hfiber a]
    dsimp only [Bc]
    rw [Finset.sum_sub_distrib, Finset.sum_const, hS, Finset.card_range, nsmul_eq_mul, h2]
    norm_num
  have hrowP : ∀ a ∈ S, ∑ x ∈ S, P a x * Bc a x = (∑ x ∈ A a, (n a x : ℚ)) - (m:ℚ) := by
    intro a ha
    have ha' : a < q := by rw [hS] at ha; simpa using ha
    have hAsub : A a ⊆ S := by rw [hS]; exact (hA a ha').1
    have hAcard : (A a).card = m := (hA a ha').2
    have hsplit : ∀ x, P a x * Bc a x
        = (if x ∈ A a then Bc a x else 0) - ((m:ℚ)/(q:ℚ)) * Bc a x := by
      intro x; dsimp only [P]; split_ifs <;> ring
    have hI : ∑ x ∈ S, (if x ∈ A a then Bc a x else 0) = ∑ x ∈ A a, Bc a x := by
      rw [← Finset.sum_filter]
      have hfil : S.filter (fun x => x ∈ A a) = A a := by
        ext x; simp only [Finset.mem_filter]; constructor
        · rintro ⟨_, hx⟩; exact hx
        · intro hx; exact ⟨hAsub hx, hx⟩
      rw [hfil]
    have hAsum : ∑ x ∈ A a, Bc a x = (∑ x ∈ A a, (n a x : ℚ)) - (m:ℚ) := by
      dsimp only [Bc]
      rw [Finset.sum_sub_distrib, Finset.sum_const, hAcard, nsmul_eq_mul, mul_one]
    simp only [hsplit]
    rw [Finset.sum_sub_distrib, hI, hAsum, ← Finset.mul_sum, hBzeroQ a ha]
    ring
  have hPB : ∑ a ∈ S, ∑ x ∈ S, P a x * Bc a x = (Hs:ℚ) - (q:ℚ)*(m:ℚ) := by
    rw [Finset.sum_congr rfl hrowP]
    rw [Finset.sum_sub_distrib, Finset.sum_const, hS, Finset.card_range, nsmul_eq_mul]
    have hcast : (∑ a ∈ S, ∑ x ∈ A a, (n a x : ℚ)) = (Hs:ℚ) := by
      have h1 : ∀ a ∈ S, (∑ x ∈ A a, (n a x : ℚ)) = ((∑ x ∈ A a, n a x : ℕ) : ℚ) := by
        intro a ha; rw [Nat.cast_sum]
      rw [Finset.sum_congr rfl h1, ← Nat.cast_sum, ← hH]
    rw [hcast]
  have hP2row : ∀ a ∈ S, ∑ x ∈ S, (P a x)^2 = (m:ℚ) * ((q:ℚ)-(m:ℚ)) / (q:ℚ) := by
    intro a ha
    have ha' : a < q := by rw [hS] at ha; simpa using ha
    have hAsub : A a ⊆ S := by rw [hS]; exact (hA a ha').1
    have hAcard : (A a).card = m := (hA a ha').2
    have hrm : ((m:ℚ)/(q:ℚ)) = (m:ℚ) * (q:ℚ)⁻¹ := by rw [div_eq_mul_inv]
    have hterm : ∀ x, (P a x)^2
        = (1 - 2*((m:ℚ)/(q:ℚ))) * (if x ∈ A a then (1:ℚ) else 0) + ((m:ℚ)/(q:ℚ))^2 := by
      intro x; dsimp only [P]; split_ifs <;> ring
    have hI1 : ∑ x ∈ S, (if x ∈ A a then (1:ℚ) else 0) = (m:ℚ) := by
      rw [← Finset.sum_filter]
      have hfil : S.filter (fun x => x ∈ A a) = A a := by
        ext x; simp only [Finset.mem_filter]; constructor
        · rintro ⟨_, hx⟩; exact hx
        · intro hx; exact ⟨hAsub hx, hx⟩
      rw [hfil, Finset.sum_const, hAcard, nsmul_eq_mul, mul_one]
    simp only [hterm, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, hI1, Finset.sum_const, hS, Finset.card_range, nsmul_eq_mul]
    field_simp
    ring
  have hP2 : ∑ a ∈ S, ∑ x ∈ S, (P a x)^2 = (m:ℚ) * ((q:ℚ)-(m:ℚ)) := by
    rw [Finset.sum_congr rfl hP2row]
    rw [Finset.sum_const, hS, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hBc2 : ∑ a ∈ S, ∑ x ∈ S, (Bc a x)^2 ≤ 4*(q:ℚ)*((q:ℚ)-1) := by
    have h0 : ∑ a ∈ S, ∑ x ∈ S, ((n a x : ℤ) - 1)^2 ≤ ((4*q*(q-1) : ℕ) : ℤ) := hB2
    have h1 : ((∑ a ∈ S, ∑ x ∈ S, ((n a x : ℤ) - 1)^2 : ℤ) : ℚ)
        = ∑ a ∈ S, ∑ x ∈ S, (Bc a x)^2 := by
      push_cast
      apply Finset.sum_congr rfl; intro a ha
      apply Finset.sum_congr rfl; intro x hx
      dsimp only [Bc]
    have h2 : (((4*q*(q-1) : ℕ) : ℤ) : ℚ) = 4*(q:ℚ)*((q:ℚ)-1) := by
      have hqm : ((q-1:ℕ):ℚ) = (q:ℚ)-1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ q)]; norm_num
      push_cast; rw [hqm]
    calc ∑ a ∈ S, ∑ x ∈ S, (Bc a x)^2
        = ((∑ a ∈ S, ∑ x ∈ S, ((n a x : ℤ) - 1)^2 : ℤ) : ℚ) := h1.symm
      _ ≤ ((((4*q*(q-1) : ℕ) : ℤ) : ℚ)) := by exact_mod_cast h0
      _ = 4*(q:ℚ)*((q:ℚ)-1) := h2
  have hCS : (∑ a ∈ S, ∑ x ∈ S, P a x * Bc a x)^2
      ≤ (∑ a ∈ S, ∑ x ∈ S, (P a x)^2) * (∑ a ∈ S, ∑ x ∈ S, (Bc a x)^2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := S ×ˢ S)
      (f := fun p : ℕ × ℕ => P p.1 p.2) (g := fun p : ℕ × ℕ => Bc p.1 p.2)
    simpa [Finset.sum_product] using h
  have hmain : ((Hs:ℚ) - (q:ℚ)*(m:ℚ))^2
      ≤ 4*(q:ℚ)*((q:ℚ)-1)*(m:ℚ)*((q:ℚ)-(m:ℚ)) := by
    rw [← hPB]
    refine le_trans hCS ?_
    rw [hP2]
    have hnonneg : (0:ℚ) ≤ (m:ℚ) * ((q:ℚ) - (m:ℚ)) := by
      apply mul_nonneg (by positivity)
      have hqm : (m:ℚ) ≤ (q:ℚ) := by exact_mod_cast hm
      linarith
    calc (m:ℚ) * ((q:ℚ) - (m:ℚ)) * (∑ a ∈ S, ∑ x ∈ S, (Bc a x)^2)
        ≤ (m:ℚ) * ((q:ℚ) - (m:ℚ)) * (4*(q:ℚ)*((q:ℚ)-1)) := by
          exact mul_le_mul_of_nonneg_left hBc2 hnonneg
      _ = 4*(q:ℚ)*((q:ℚ)-1)*(m:ℚ)*((q:ℚ)-(m:ℚ)) := by ring
  have hdist : ((Nat.dist Hs (q*m) : ℚ))^2 = ((Hs:ℚ) - (q:ℚ)*(m:ℚ))^2 := by
    rcases le_total Hs (q*m) with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle]
      have h1 : ((q*m - Hs : ℕ) : ℚ) = (q:ℚ)*(m:ℚ) - (Hs:ℚ) := by
        rw [Nat.cast_sub hle]; push_cast; ring
      rw [h1]; ring
    · rw [Nat.dist_eq_sub_of_le_right hle]
      have h1 : ((Hs - q*m : ℕ) : ℚ) = (Hs:ℚ) - (q:ℚ)*(m:ℚ) := by
        rw [Nat.cast_sub hle]; push_cast; ring
      rw [h1]
  have hfinalQ : ((Nat.dist Hs (q*m) : ℚ))^2 ≤ ((4*q*(q-1)*m*(q-m) : ℕ) : ℚ) := by
    rw [hdist]
    have hrc : ((4*q*(q-1)*m*(q-m) : ℕ) : ℚ)
        = 4*(q:ℚ)*((q:ℚ)-1)*(m:ℚ)*((q:ℚ)-(m:ℚ)) := by
      have h1 : ((q-1:ℕ):ℚ) = (q:ℚ)-1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ q)]; norm_num
      have h2 : ((q-m:ℕ):ℚ) = (q:ℚ)-(m:ℚ) := by
        rw [Nat.cast_sub hm]
      push_cast; rw [h1, h2]
    rw [hrc]
    exact hmain
  exact_mod_cast hfinalQ
