import Mathlib

theorem Conjectures.Goldbach.Hpz61vCover : (by
  classical
  exact
    ∀ (S : Finset ℕ) (A B P Q a : ℕ) (w : ℕ → ℚ),
      A ≤ B → 0 < Q → Nat.Coprime a Q → B < (P+1)^3 →
      (∀ n ∈ S, A ≤ n ∧ n ≤ B ∧ n % Q = a % Q ∧ 2 ≤ n ∧ ¬ Nat.Prime n ∧
        ∀ p : ℕ, Nat.Prime p → p ∣ n → P < p) →
      let F := (Finset.Ioc P (B/(P+1))).filter Nat.Prime
      (∀ p ∈ F, 0 ≤ w p) →
      (∀ p ∈ F, ∀ q ∈ F, A ≤ p*q → p*q ≤ B → (p * q) % Q = a % Q →
        1 ≤ w p + (if p = q then 0 else w q)) →
      (S.card : ℚ) ≤ ∑ p ∈ F, w p * ((1 + (B-A)/(Q*p) : ℕ) : ℚ)) := by
  classical
  intro S A B P Q a w _hAB _hQ hcop hB hS F hw hcover
  have hsemiprime : ∀ n ∈ S, ∃ p ∈ F, ∃ q ∈ F, p * q = n := by
    intro n hn
    rcases hS n hn with ⟨_hAn, hnB, _hnQ, hn2, hnNP, hmin⟩
    set p := n.minFac
    have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ n := Nat.minFac_dvd n
    have hPp : P < p := hmin p hp_prime hp_dvd
    set q := n / p
    have hmul : p * q = n := Nat.mul_div_cancel' hp_dvd
    have hq_ne0 : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      omega
    have hq_ne1 : q ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hmul
      exact hnNP (hmul ▸ hp_prime)
    have hq2 : 2 ≤ q := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hq_ne0) hq_ne1.symm)
    have hq_dvd : q ∣ n := ⟨p, by rw [mul_comm, hmul]⟩
    have hq_prime : Nat.Prime q := by
      by_contra hqNP
      set r := q.minFac
      have hr_prime : Nat.Prime r := Nat.minFac_prime (by omega)
      have hr_dvd_q : r ∣ q := Nat.minFac_dvd q
      set s := q / r
      have hrs : r * s = q := Nat.mul_div_cancel' hr_dvd_q
      have hs_ne0 : s ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hrs
        omega
      have hs_ne1 : s ≠ 1 := by
        intro h1
        rw [h1, mul_one] at hrs
        exact hqNP (hrs ▸ hr_prime)
      have hs2 : 2 ≤ s := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hs_ne0) hs_ne1.symm)
      have hs_dvd_q : s ∣ q := ⟨r, by rw [mul_comm, hrs]⟩
      set t := s.minFac
      have ht_prime : Nat.Prime t := Nat.minFac_prime (by omega)
      have ht_dvd_s : t ∣ s := Nat.minFac_dvd s
      have hPr : P < r := hmin r hr_prime (dvd_trans hr_dvd_q hq_dvd)
      have hPt : P < t := hmin t ht_prime (dvd_trans ht_dvd_s (dvd_trans hs_dvd_q hq_dvd))
      have hts : t ≤ s := Nat.le_of_dvd (by omega) ht_dvd_s
      have hcube : (P + 1) ^ 3 ≤ n := by
        calc
          (P + 1) ^ 3 = (P + 1) * ((P + 1) * (P + 1)) := by ring
          _ ≤ p * (r * s) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
          _ = n := by rw [hrs, hmul]
      omega
    have hPq : P < q := hmin q hq_prime hq_dvd
    have hp_le : p ≤ B / (P + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos P)).mpr (by
        calc
          p * (P + 1) ≤ p * q := Nat.mul_le_mul_left p (by omega)
          _ = n := hmul
          _ ≤ B := hnB)
    have hq_le : q ≤ B / (P + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos P)).mpr (by
        calc
          q * (P + 1) ≤ q * p := Nat.mul_le_mul_left q (by omega)
          _ = p * q := mul_comm q p
          _ = n := hmul
          _ ≤ B := hnB)
    refine ⟨p, ?_, q, ?_, hmul⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hPp, hp_le⟩, hp_prime⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hPq, hq_le⟩, hq_prime⟩
  have hcharge : ∀ n ∈ S, (1 : ℚ) ≤ ∑ p ∈ F, if p ∣ n then w p else 0 := by
    intro n hn
    rcases hS n hn with ⟨hAn, hnB, hnQ, _, _, _⟩
    rcases hsemiprime n hn with ⟨p, hpF, q, hqF, hmul⟩
    have hcov := hcover p hpF q hqF (by rw [hmul]; exact hAn) (by rw [hmul]; exact hnB)
      (by rw [hmul]; exact hnQ)
    have hp_dvd : p ∣ n := ⟨q, hmul.symm⟩
    have hq_dvd : q ∣ n := ⟨p, by rw [mul_comm, hmul]⟩
    have hnonneg : ∀ r ∈ F, (0 : ℚ) ≤ if r ∣ n then w r else 0 := by
      intro r hr
      by_cases hd : r ∣ n
      · simp only [hd, ↓reduceIte]
        exact hw r hr
      · simp only [hd, ↓reduceIte]
        exact le_rfl
    by_cases hpq : p = q
    · simp only [hpq, ↓reduceIte, add_zero] at hcov
      have hsingle := Finset.single_le_sum hnonneg hqF
      simp only [hq_dvd, ↓reduceIte] at hsingle
      exact le_trans hcov hsingle
    · simp only [hpq, ↓reduceIte] at hcov
      have hsub : ({p, q} : Finset ℕ) ⊆ F :=
        Finset.insert_subset_iff.mpr ⟨hpF, Finset.singleton_subset_iff.mpr hqF⟩
      have hpair := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r hr _ => hnonneg r hr)
      rw [Finset.sum_pair hpq] at hpair
      simp only [hp_dvd, hq_dvd, ↓reduceIte] at hpair
      exact le_trans hcov hpair
  have hcap : ∀ p ∈ F, (S.filter (fun n => p ∣ n)).card ≤ 1 + (B - A) / (Q * p) := by
    intro p hpF
    set T := S.filter (fun n => p ∣ n)
    by_cases hT : T.Nonempty
    · set m₀ := T.min' hT
      have hm₀T : m₀ ∈ T := Finset.min'_mem T hT
      have hm₀S : m₀ ∈ S := (Finset.mem_filter.mp hm₀T).1
      have hp_dvd_m₀ : p ∣ m₀ := (Finset.mem_filter.mp hm₀T).2
      rcases hS m₀ hm₀S with ⟨hAm₀, _hm₀B, hm₀Q, _, _, _⟩
      have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hpF).2
      have hndvd : ¬ p ∣ Q := by
        intro hpQ
        have h1 : Q * (m₀ / Q) + m₀ % Q = m₀ := Nat.div_add_mod m₀ Q
        have h2 : p ∣ m₀ % Q :=
          (Nat.dvd_add_right (dvd_mul_of_dvd_left hpQ (m₀ / Q))).mp (by rwa [h1])
        rw [hm₀Q] at h2
        have h3 : p ∣ a := by
          rw [← Nat.div_add_mod a Q]
          exact dvd_add (dvd_mul_of_dvd_left hpQ (a / Q)) h2
        have h4 : p ∣ Nat.gcd a Q := Nat.dvd_gcd h3 hpQ
        rw [hcop.gcd_eq_one] at h4
        exact hp_prime.not_dvd_one h4
      have hcop_Qp : Nat.Coprime Q p := (hp_prime.coprime_iff_not_dvd.mpr hndvd).symm
      have hdvd_diff : ∀ n ∈ T, Q * p ∣ n - m₀ := by
        intro n hnT
        have hnS : n ∈ S := (Finset.mem_filter.mp hnT).1
        have hp_dvd_n : p ∣ n := (Finset.mem_filter.mp hnT).2
        rcases hS n hnS with ⟨_, _, hnQ, _, _, _⟩
        have hm₀_le : m₀ ≤ n := Finset.min'_le T n hnT
        have hp_sub : p ∣ n - m₀ := by
          rcases hp_dvd_n with ⟨kn, hkn⟩
          rcases hp_dvd_m₀ with ⟨km, hkm⟩
          refine ⟨kn - km, ?_⟩
          rw [Nat.mul_sub_left_distrib, ← hkn, ← hkm]
        have hQ_sub : Q ∣ n - m₀ := by
          have hdn := Nat.div_add_mod n Q
          have hdm := Nat.div_add_mod m₀ Q
          have hmod : n % Q = m₀ % Q := by rw [hnQ, hm₀Q]
          refine ⟨n / Q - m₀ / Q, ?_⟩
          rw [Nat.mul_sub_left_distrib]
          omega
        exact hcop_Qp.mul_dvd_of_dvd_of_dvd hQ_sub hp_sub
      have hcard_le : T.card ≤ (Finset.range (1 + (B - A) / (Q * p))).card := by
        refine Finset.card_le_card_of_injOn (fun n => (n - m₀) / (Q * p)) ?_ ?_
        · intro n hnT
          have hnS : n ∈ S := (Finset.mem_filter.mp hnT).1
          rcases hS n hnS with ⟨_, hnB, _, _, _, _⟩
          have hdiff_le : n - m₀ ≤ B - A := by omega
          have hdiv_le : (n - m₀) / (Q * p) ≤ (B - A) / (Q * p) := Nat.div_le_div_right hdiff_le
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv_le |> fun h => by rwa [Nat.add_comm]))
        · intro n₁ hn₁ n₂ hn₂ heq
          dsimp only at heq
          have h1 := Nat.mul_div_cancel' (hdvd_diff n₁ hn₁)
          have h2 := Nat.mul_div_cancel' (hdvd_diff n₂ hn₂)
          have hle₁ : m₀ ≤ n₁ := Finset.min'_le T n₁ hn₁
          have hle₂ : m₀ ≤ n₂ := Finset.min'_le T n₂ hn₂
          have hsub_eq : n₁ - m₀ = n₂ - m₀ := by
            rw [← h1, ← h2, heq]
          omega
      simpa [Finset.card_range] using hcard_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.card_empty]
      exact Nat.zero_le _
  calc
    (S.card : ℚ) = ∑ _n ∈ S, (1 : ℚ) := by simp
    _ ≤ ∑ n ∈ S, ∑ p ∈ F, if p ∣ n then w p else 0 :=
      Finset.sum_le_sum (fun n hn => hcharge n hn)
    _ = ∑ p ∈ F, ∑ n ∈ S, if p ∣ n then w p else 0 := Finset.sum_comm
    _ = ∑ p ∈ F, w p * ((S.filter (fun n => p ∣ n)).card : ℚ) := by
      refine Finset.sum_congr rfl ?_
      intro p _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ F, w p * ((1 + (B - A) / (Q * p) : ℕ) : ℚ) := by
      refine Finset.sum_le_sum ?_
      intro p hpF
      refine mul_le_mul_of_nonneg_left ?_ (hw p hpF)
      exact_mod_cast hcap p hpF
