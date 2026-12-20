import Mathlib

theorem Conjectures.Goldbach.Hpk18sResidueSlice : (by
  classical
  exact
    ∀ (A : Finset ℕ) (L H p d r : ℕ), 0 < L → L ≤ H → Nat.Prime p → 2 < p →
    0 < d → r < d → (∀ a ∈ A, Odd a ∧ a < 2 * L) →
    let F := fun a b : ℕ => ((Finset.Icc p b).filter
      (fun q => Nat.Prime q ∧ (a + p * q) % (2 * d) = 2 * r)).card
    (∑ t ∈ (Finset.Icc L H).filter (fun i => i % d = r),
      (A.filter (fun a => p ∣ (2 * t - a) ∧ p ^ 2 ≤ 2 * t - a ∧ Nat.Prime ((2 * t - a) / p))).card) =
      ∑ a ∈ A, (F a ((2 * H - a) / p) - F a ((2 * L - a - 1) / p))) := by
  classical
  intro A L H p d r hL hLH hp hp2 hd hrd hA F
  have hp_pos : 0 < p := hp.pos
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hswap :
      (∑ t ∈ (Finset.Icc L H).filter (fun i => i % d = r),
        (A.filter (fun a => p ∣ (2 * t - a) ∧ p ^ 2 ≤ 2 * t - a ∧ Nat.Prime ((2 * t - a) / p))).card) =
      ∑ a ∈ A, ((Finset.Icc L H).filter (fun t =>
        t % d = r ∧ p ∣ (2 * t - a) ∧ p ^ 2 ≤ 2 * t - a ∧ Nat.Prime ((2 * t - a) / p))).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    by_cases h1 : t % d = r <;> simp [h1]
  rw [hswap]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  obtain ⟨ha_odd, ha_lt⟩ := hA a ha
  let S_H := (Finset.Icc p ((2 * H - a) / p)).filter
    (fun q => Nat.Prime q ∧ (a + p * q) % (2 * d) = 2 * r)
  let S_L := (Finset.Icc p ((2 * L - a - 1) / p)).filter
    (fun q => Nat.Prime q ∧ (a + p * q) % (2 * d) = 2 * r)
  have hsub : S_L ⊆ S_H := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    have hdiv : (2 * L - a - 1) / p ≤ (2 * H - a) / p := Nat.div_le_div_right (by omega)
    exact ⟨⟨hq.1.1, le_trans hq.1.2 hdiv⟩, hq.2⟩
  have hdiff : F a ((2 * H - a) / p) - F a ((2 * L - a - 1) / p) = (S_H \ S_L).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  rw [hdiff]
  refine Finset.card_bij (fun t _ => (2 * t - a) / p) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    rcases ht with ⟨⟨htL, htH⟩, htd, hpdvd, hp2le, hqprime⟩
    have hmul : p * ((2 * t - a) / p) = 2 * t - a := Nat.mul_div_cancel' hpdvd
    have h2t : a + p * ((2 * t - a) / p) = 2 * t := by omega
    rw [Finset.mem_sdiff]
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, hqprime, ?_⟩
      · have hsq : p * p ≤ p * ((2 * t - a) / p) := by
          rw [← sq, hmul]
          exact hp2le
        exact Nat.le_of_mul_le_mul_left hsq hp_pos
      · exact Nat.div_le_div_right (by omega)
      · rw [h2t, Nat.mul_mod_mul_left, htd]
    · intro hmem
      rw [Finset.mem_filter, Finset.mem_Icc] at hmem
      have h1 : p * ((2 * t - a) / p) ≤ p * ((2 * L - a - 1) / p) :=
        Nat.mul_le_mul_left p hmem.1.2
      have h2 : p * ((2 * L - a - 1) / p) ≤ 2 * L - a - 1 := Nat.mul_div_le _ _
      omega
  · intro t1 ht1 t2 ht2 heq
    rw [Finset.mem_filter, Finset.mem_Icc] at ht1 ht2
    have h1 : p * ((2 * t1 - a) / p) = 2 * t1 - a := Nat.mul_div_cancel' ht1.2.2.1
    have h2 : p * ((2 * t2 - a) / p) = 2 * t2 - a := Nat.mul_div_cancel' ht2.2.2.1
    rw [heq] at h1
    omega
  · intro q hq
    rw [Finset.mem_sdiff] at hq
    rcases hq with ⟨hqH, hqL⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hqH
    rcases hqH with ⟨⟨hpq, hq_leH⟩, hqprime, hqmod⟩
    have hq_gtL : (2 * L - a - 1) / p < q := by
      by_contra hle
      push_neg at hle
      apply hqL
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hpq, hle⟩, hqprime, hqmod⟩
    have hq_odd : Odd q := hqprime.odd_of_ne_two (by omega)
    have heven : Even (a + p * q) := ha_odd.add_odd (hp_odd.mul hq_odd)
    let t := (a + p * q) / 2
    have h2t : 2 * t = a + p * q := by
      rcases heven with ⟨k, hk⟩
      have : t = k := by
        dsimp only [t]
        omega
      omega
    have hsub_eq : 2 * t - a = p * q := by omega
    have hdiv_eq : (2 * t - a) / p = q := by
      rw [hsub_eq, Nat.mul_div_cancel_left q hp_pos]
    refine ⟨t, ?_, hdiv_eq⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · have hlt : 2 * L - a - 1 < p * ((2 * L - a - 1) / p + 1) :=
        Nat.lt_mul_div_succ (2 * L - a - 1) hp_pos
      have hle : p * ((2 * L - a - 1) / p + 1) ≤ p * q :=
        Nat.mul_le_mul_left p hq_gtL
      omega
    · have h1 : p * q ≤ p * ((2 * H - a) / p) := Nat.mul_le_mul_left p hq_leH
      have h2 : p * ((2 * H - a) / p) ≤ 2 * H - a := Nat.mul_div_le _ _
      omega
    · have hm : 2 * (t % d) = 2 * r := by
        rw [← Nat.mul_mod_mul_left, h2t, hqmod]
      omega
    · rw [hsub_eq]
      exact dvd_mul_right p q
    · rw [hsub_eq, sq]
      exact Nat.mul_le_mul_left p hpq
    · rw [hdiv_eq]
      exact hqprime
