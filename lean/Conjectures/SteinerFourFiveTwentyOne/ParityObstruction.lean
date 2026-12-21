import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.ParityObstruction : (by
    classical
    exact
      ∀ L : Finset (Finset (Fin 21)), (∀ Q ∈ L, Q.card = 4) →
      (∃ S : Finset (Finset (Fin 21)), Odd S.card ∧
        (∀ U ∈ S, U.card = 3 ∧ (L.filter (fun Q => U ⊆ Q)).card = 2) ∧
        (∀ Q ∈ L, Even (S.filter (fun U => U ⊆ Q)).card)) →
      ¬ ∃ c : Finset (Fin 21) → Bool,
        ∀ Q ∈ L, ∀ R ∈ L, (Q ∩ R).card = 3 → c Q ≠ c R) := by
  classical
  intro L hL ⟨S, hS_odd, hU, hQ_even⟩ ⟨c, hc⟩
  let Lt : Finset (Finset (Fin 21)) := L.filter (fun Q => c Q = true)
  have hdc :
      ∑ U ∈ S, (Lt.filter (fun Q => U ⊆ Q)).card =
        ∑ Q ∈ Lt, (S.filter (fun U => U ⊆ Q)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hleft : ∀ U ∈ S, (Lt.filter (fun Q => U ⊆ Q)).card = 1 := by
    intro U hUS
    obtain ⟨hU_card, hU_deg⟩ := hU U hUS
    rw [Finset.card_eq_two] at hU_deg
    obtain ⟨Q1, Q2, hQ12, hpair⟩ := hU_deg
    have hQ1_mem : Q1 ∈ L.filter (fun Q => U ⊆ Q) := by
      rw [hpair]
      exact Finset.mem_insert_self Q1 {Q2}
    have hQ2_mem : Q2 ∈ L.filter (fun Q => U ⊆ Q) := by
      rw [hpair]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self Q2)
    rw [Finset.mem_filter] at hQ1_mem hQ2_mem
    have hU_sub : U ⊆ Q1 ∩ Q2 := Finset.subset_inter hQ1_mem.2 hQ2_mem.2
    have h_ge3 : 3 ≤ (Q1 ∩ Q2).card := by
      have hle := Finset.card_le_card hU_sub
      omega
    have h_le4 : (Q1 ∩ Q2).card ≤ 4 := by
      have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := Q1) (s₂ := Q2))
      have hQ1_card := hL Q1 hQ1_mem.1
      omega
    have h_ne4 : (Q1 ∩ Q2).card ≠ 4 := by
      intro h4
      have heq1 : Q1 ∩ Q2 = Q1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by rw [hL Q1 hQ1_mem.1, h4])
      have hsub12 : Q1 ⊆ Q2 := by
        rw [← heq1]
        exact Finset.inter_subset_right
      have heq12 : Q1 = Q2 :=
        Finset.eq_of_subset_of_card_le hsub12
          (by rw [hL Q1 hQ1_mem.1, hL Q2 hQ2_mem.1])
      exact hQ12 heq12
    have h_inter3 : (Q1 ∩ Q2).card = 3 := by omega
    have hc_ne : c Q1 ≠ c Q2 := hc Q1 hQ1_mem.1 Q2 hQ2_mem.1 h_inter3
    have hflt :
        Lt.filter (fun Q => U ⊆ Q) =
          ({Q1, Q2} : Finset (Finset (Fin 21))).filter (fun Q => c Q = true) := by
      dsimp [Lt]
      rw [Finset.filter_comm, hpair]
    rw [hflt]
    cases h1 : c Q1 <;> cases h2 : c Q2
    · rw [h1, h2] at hc_ne
      exact False.elim (hc_ne rfl)
    · rw [Finset.card_eq_one]
      refine ⟨Q2, ?_⟩
      ext Q
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, htrue⟩
        · rw [h1] at htrue
          cases htrue
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, h2⟩
    · rw [Finset.card_eq_one]
      refine ⟨Q1, ?_⟩
      ext Q
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, htrue⟩
        · rfl
        · rw [h2] at htrue
          cases htrue
      · rintro rfl
        exact ⟨Or.inl rfl, h1⟩
    · rw [h1, h2] at hc_ne
      exact False.elim (hc_ne rfl)
  have hsum_left : ∑ U ∈ S, (Lt.filter (fun Q => U ⊆ Q)).card = S.card := by
    rw [Finset.sum_congr rfl (fun U hUS => hleft U hUS), Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_even : Even (∑ Q ∈ Lt, (S.filter (fun U => U ⊆ Q)).card) := by
    rw [even_iff_two_dvd]
    refine Finset.dvd_sum (fun Q hQ => ?_)
    rw [← even_iff_two_dvd]
    exact hQ_even Q (Finset.mem_filter.mp hQ).1
  rw [hsum_left] at hdc
  rw [← hdc] at hsum_even
  rw [Nat.even_iff] at hsum_even
  rw [Nat.odd_iff] at hS_odd
  omega
