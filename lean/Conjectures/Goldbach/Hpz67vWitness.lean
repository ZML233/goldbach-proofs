import Mathlib

private lemma hpz67vSplitAux (e : ℕ → ℚ) (p m : ℕ) (hp : Nat.Prime p) (hm : 0 < m)
    (hcop : Nat.Coprime p m) :
    (∑ d ∈ (p*m).divisors, e d) = (∑ d ∈ m.divisors, e d) + e p +
      ∑ d ∈ m.divisors.erase 1, e (p*d) := by
  classical
  set D : Finset ℕ := m.divisors with hD
  set Ip : Finset ℕ := D.image (fun d => p * d) with hIp
  have hpm : ¬ p ∣ m := hp.coprime_iff_not_dvd.mp hcop
  have hp0 : p ≠ 0 := hp.pos.ne'
  have hmne : m ≠ 0 := by omega
  have hpm0 : p * m ≠ 0 := Nat.mul_ne_zero hp0 hmne
  have hdiv : (p * m).divisors = D ∪ Ip := by
    ext x
    simp only [Finset.mem_union, hD, hIp, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨hxdiv, -⟩
      by_cases hpx : p ∣ x
      · obtain ⟨k, rfl⟩ := hpx
        right
        refine ⟨k, ⟨?_, hmne⟩, rfl⟩
        obtain ⟨t, ht⟩ := hxdiv
        refine ⟨t, ?_⟩
        apply Nat.mul_left_cancel hp.pos
        calc p * m = p * k * t := ht
          _ = p * (k * t) := by ring
      · left
        have hcopxp : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr hpx).symm
        have h2 : x ∣ m * p := by
          rw [mul_comm]
          exact hxdiv
        exact ⟨Nat.Coprime.dvd_of_dvd_mul_right hcopxp h2, hmne⟩
    · rintro (⟨hx, -⟩ | ⟨k, ⟨hk, -⟩, rfl⟩)
      · exact ⟨hx.trans (Nat.dvd_mul_left m p), hpm0⟩
      · obtain ⟨t, rfl⟩ := hk
        exact ⟨⟨t, by ring⟩, hpm0⟩
  have hdisj : Disjoint D Ip := by
    rw [Finset.disjoint_left]
    intro x hxD hxIp
    have hxd : x ∣ m := (Nat.mem_divisors.mp (hD ▸ hxD)).1
    simp only [hIp, Finset.mem_image] at hxIp
    obtain ⟨k, -, rfl⟩ := hxIp
    exact hpm (dvd_trans (dvd_mul_right p k) hxd)
  have hsum : (∑ x ∈ (p * m).divisors, e x) = (∑ x ∈ D, e x) + (∑ x ∈ Ip, e x) := by
    rw [hdiv]
    exact Finset.sum_union hdisj
  have himg : (∑ x ∈ Ip, e x) = ∑ d ∈ D, e (p * d) := by
    rw [hIp]
    exact Finset.sum_image (fun a _ b _ h => Nat.mul_left_cancel hp.pos h)
  have h1D : 1 ∈ D := by
    rw [hD]
    exact Nat.one_mem_divisors.mpr hmne
  have herase : (∑ d ∈ D, e (p * d)) = e p + ∑ d ∈ D.erase 1, e (p * d) := by
    have h := Finset.add_sum_erase D (fun d => e (p * d)) h1D
    simpa [Nat.mul_one] using h.symm
  rw [hsum, himg, herase]
  ring

theorem Conjectures.Goldbach.Hpz67vWitness : (by
  classical
  exact
    ∀ (P : Finset ℕ) (e : ℕ → ℚ) (X : ℕ) (s t : ℚ),
      (∀ p ∈ P, Nat.Prime p) → 0 ≤ s → 0 ≤ t →
      let H := fun n : ℕ => ∑ d ∈ n.divisors, e d
      let C := fun p : ℕ => ((Finset.range p).filter fun m =>
        2 ≤ m ∧ p*m ≤ X ∧ H m + (∑ d ∈ m.divisors.erase 1, e (p*d)) ≤ s).card
      let B := P.filter (fun p => e p < -(s+t))
      (∑ p ∈ B, C p) ≤ ((Finset.range (X+1)).filter fun n =>
        2 ≤ n ∧ ¬ Nat.Prime n ∧ H n < -t).card) := by
  classical
  intro P e X s t hP hs ht
  dsimp only
  let H : ℕ → ℚ := fun n => ∑ d ∈ n.divisors, e d
  let Ap : ℕ → Finset ℕ := fun p => (Finset.range p).filter fun m =>
        2 ≤ m ∧ p*m ≤ X ∧ H m + (∑ d ∈ m.divisors.erase 1, e (p*d)) ≤ s
  let B : Finset ℕ := P.filter (fun p => e p < -(s+t))
  let G : Finset ℕ := (Finset.range (X+1)).filter fun n =>
        2 ≤ n ∧ ¬ Nat.Prime n ∧ H n < -t
  let Q : ℕ → Finset ℕ := fun p => (Ap p).image (fun m => p*m)
  change (∑ p ∈ B, (Ap p).card) ≤ G.card
  have hp_of_mem_B : ∀ p ∈ B, Nat.Prime p := by
    intro p hpB
    apply hP p
    exact (Finset.mem_filter.mp hpB).1
  have hep_of_mem_B : ∀ p ∈ B, e p < -(s+t) := by
    intro p hpB
    exact (Finset.mem_filter.mp hpB).2
  have hsub : ∀ p ∈ B, Q p ⊆ G := by
    intro p hpB
    have hp : Nat.Prime p := hp_of_mem_B p hpB
    have hep : e p < -(s+t) := hep_of_mem_B p hpB
    intro n hn
    simp only [Q, Ap, G, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hn ⊢
    obtain ⟨m, ⟨hmrange, hm2, hpmX, hcond⟩, rfl⟩ := hn
    have hm0 : 0 < m := by omega
    have hcop : Nat.Coprime p m := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      have hle : p ≤ m := Nat.le_of_dvd hm0 hdvd
      omega
    have hsp := hpz67vSplitAux e p m hp hm0 hcop
    have hHn_eq : H (p*m) = (H m + (∑ d ∈ m.divisors.erase 1, e (p*d))) + e p := by
      dsimp only [H]
      rw [hsp]
      ring
    have hHn : H (p*m) < -t := by
      rw [hHn_eq]
      linarith
    have hnp : ¬ Nat.Prime (p*m) := by
      intro hprime
      have hdiv : p ∣ p*m := dvd_mul_right p m
      rcases hprime.eq_one_or_self_of_dvd p hdiv with h1 | h2
      · have := hp.two_le
        omega
      · have hm1 : m = 1 := by
          apply Nat.mul_left_cancel hp.pos
          rw [mul_one]
          exact h2.symm
        omega
    refine ⟨?_, ?_, hnp, hHn⟩
    · omega
    · have := hp.two_le
      nlinarith
  have hdisj : (B : Set ℕ).PairwiseDisjoint Q := by
    intro p hpB p' hpB' hne
    change Disjoint (Q p) (Q p')
    rw [Finset.disjoint_left]
    intro n hnp hnp'
    simp only [Q, Ap, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hnp hnp'
    obtain ⟨m, ⟨hmr, hm2, -, -⟩, rfl⟩ := hnp
    obtain ⟨m', ⟨hmr', -, -, -⟩, hm'eq⟩ := hnp'
    have hp : Nat.Prime p := hp_of_mem_B p hpB
    have hp' : Nat.Prime p' := hp_of_mem_B p' hpB'
    have hcop : Nat.Coprime p p' := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      rcases hp'.eq_one_or_self_of_dvd p hdvd with h1 | h2
      · have := hp.two_le
        omega
      · exact hne h2
    have hp'dvd : p' ∣ p*m := by
      rw [← hm'eq]
      exact dvd_mul_right p' m'
    have hppdvd : p * p' ∣ p * m := hcop.mul_dvd_of_dvd_of_dvd (dvd_mul_right p m) hp'dvd
    have hle : p * p' ≤ p * m := Nat.le_of_dvd (Nat.mul_pos hp.pos (by omega)) hppdvd
    by_cases hcmp : p' ≤ p
    · have h1 : p' * p' ≤ p * p' := Nat.mul_le_mul_right p' hcmp
      have h2 : p * m < p' * p' := by
        rw [← hm'eq]
        exact (Nat.mul_lt_mul_left hp'.pos).mpr hmr'
      omega
    · have hlt : p < p' := Nat.lt_of_not_le hcmp
      have h3 : p * m < p * p' := (Nat.mul_lt_mul_left hp.pos).mpr (lt_trans hmr hlt)
      omega
  have hcard : (∑ p ∈ B, (Ap p).card) = (B.biUnion Q).card := by
    rw [Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro p hpB
    have hp : Nat.Prime p := hp_of_mem_B p hpB
    simp only [Q]
    exact (Finset.card_image_of_injOn (fun a _ b _ h => Nat.mul_left_cancel hp.pos h)).symm
  rw [hcard]
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_biUnion] at hn
  obtain ⟨p, hpB, hnp⟩ := hn
  exact hsub p hpB hnp
