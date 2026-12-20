import Mathlib

private theorem rat_den_div_natCast {n : ℤ} {d : ℕ} (hd : 0 < d) :
    ((n : ℚ) / (d : ℚ)).den = d / Nat.gcd n.natAbs d := by
  have hz : ((n : ℚ) / (d : ℚ)) = Rat.divInt n (d : ℤ) := (Rat.divInt_eq_div n (d : ℤ)).symm
  rw [hz, Rat.den_divInt]
  rw [ite_eq_right (by exact_mod_cast hd.ne')]
  rw [Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm]

private theorem rat_den_shift (x : ℚ) (j : ℕ) (D : ℕ) (hD : 0 < D) :
    ((x + (j : ℚ)) / (D : ℚ)).den =
      x.den * D / Nat.gcd ((x.num + (x.den : ℤ) * j).natAbs) (x.den * D) := by
  have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have hq : ((x + (j : ℚ)) / (D : ℚ)) =
      ((x.num + (x.den : ℤ) * j : ℤ) / ((x.den * D : ℕ) : ℚ)) := by
    have hb : (((x.den * D : ℕ) : ℚ)) ≠ 0 := by positivity
    have hxb : (x.den : ℚ) * x = (x.num : ℚ) := by
      have h := Rat.num_div_den x
      field_simp at h
      exact h.symm
    rw [div_eq_div_iff (by positivity) hb]
    push_cast
    linear_combination (D : ℚ) * hxb
  rw [hq]
  exact rat_den_div_natCast (by positivity)

private theorem den_coprime_add (x : ℚ) (j : ℕ) :
    Nat.Coprime x.den ((x.num + (x.den : ℤ) * j).natAbs) := by
  by_contra hnot
  obtain ⟨p, hp, hpden, hpnum⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  have hpint : (p : ℤ) ∣ (x.num + (x.den : ℤ) * j) := by
    have habsint : (p : ℤ) ∣ (((x.num + (x.den : ℤ) * j).natAbs : ℤ)) := by
      exact_mod_cast hpnum
    exact habsint.trans Int.natAbs_dvd_self
  have hpb : (p : ℤ) ∣ (x.den : ℤ) * j := by
    exact dvd_mul_of_dvd_left (by exact_mod_cast hpden) _
  have hpnum0 : (p : ℤ) ∣ x.num := by
    have hsub := hpint.sub hpb
    simpa using hsub
  have hpabs : p ∣ x.num.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hpnum0
  have h1 : p ∣ Nat.gcd x.num.natAbs x.den :=
    Nat.dvd_gcd hpabs hpden
  rw [x.reduced] at h1
  exact hp.not_dvd_one h1

theorem Conjectures.Goldbach.Hpz64sLayers : (by
  classical
  exact
    ∀ (D M : ℕ) (x : ℚ), 0 < D →
      let I := Finset.range D
      let d := fun j : ℕ => ((x+(j : ℚ))/(D : ℚ)).den
      (∀ j ∈ I, ∃ k ∈ D.divisors, d j = x.den * k) ∧
      (∀ k ∈ D.divisors, (I.filter (fun j => d j = x.den * k)).card ≤ k) ∧
      (I.filter (fun j => d j ≤ M)).card ≤
        ∑ k ∈ D.divisors.filter (fun k => x.den * k ≤ M), k) := by
  intro D M x hD
  set n : ℕ → ℤ := fun j => x.num + (x.den : ℤ) * j with hn
  set g : ℕ → ℕ := fun j => Nat.gcd (n j).natAbs D with hg
  set k : ℕ → ℕ := fun j => D / g j with hk
  have hgpos : ∀ j : ℕ, 0 < g j := fun j => Nat.gcd_pos_of_pos_right _ hD
  have hgdiv : ∀ j : ℕ, g j ∣ D := fun j => Nat.gcd_dvd_right _ _
  have hden : ∀ j : ℕ, ((x + (j : ℚ)) / (D : ℚ)).den = x.den * k j := by
    intro j
    rw [rat_den_shift x j D hD]
    have hcop := den_coprime_add x j
    have hgcop : Nat.gcd (n j).natAbs (x.den * D) = g j := by
      rw [hn, hg, mul_comm]
      exact Nat.Coprime.gcd_mul_right_cancel_right D hcop
    rw [hgcop]
    exact Nat.mul_div_assoc x.den (hgdiv j)
  have hkdiv : ∀ j : ℕ, k j ∈ D.divisors :=
    fun j => by
      simp only [hk]
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hgdiv j), hD.ne'⟩
  have hcount : ∀ (kk : ℕ), kk ∈ D.divisors →
      ((Finset.range D).filter (fun (j : ℕ) =>
        ((x + (j : ℚ)) / (D : ℚ)).den = x.den * kk)).card ≤ kk := by
    intro kk hkk
    have hkkpos : 0 < kk := Nat.pos_of_mem_divisors hkk
    have hDvd : kk ∣ D := (Nat.mem_divisors.mp hkk).1
    have hqpos : 0 < D / kk := Nat.div_pos (Nat.le_of_dvd hD hDvd) hkkpos
    have hsub : (Finset.range D).filter (fun (j : ℕ) =>
        ((x + (j : ℚ)) / (D : ℚ)).den = x.den * kk) ⊆
        (Finset.range D).filter (fun (j : ℕ) => (D / kk : ℤ) ∣ n j) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      rcases hj with ⟨hj, hdenj⟩
      refine ⟨hj, ?_⟩
      rw [hden j] at hdenj
      have hgeq : D / g j = kk := Nat.mul_left_cancel x.den_pos hdenj
      have hDg : D / g j * g j = D := Nat.div_mul_cancel (hgdiv j)
      rw [hgeq] at hDg
      have hgj : D / kk = g j :=
        Nat.div_eq_of_eq_mul_right hkkpos hDg.symm
      have habs : (D / kk : ℕ) ∣ (n j).natAbs := by
        rw [hgj, hg, hn]
        exact Nat.gcd_dvd_left _ _
      exact (Int.natCast_dvd_natCast.mpr habs).trans Int.natAbs_dvd_self
    have hcard : ((Finset.range D).filter (fun (j : ℕ) => (D / kk : ℤ) ∣ n j)).card ≤ kk := by
      set S : Finset ℕ := (Finset.range D).filter (fun (j : ℕ) => (D / kk : ℤ) ∣ n j) with hS
      rcases S.eq_empty_or_nonempty with hempty | hne
      · simp [hempty]
      obtain ⟨j0, hj0⟩ := hne
      have hqcop : Nat.Coprime x.den (D / kk) := by
        by_contra hnot
        obtain ⟨p, hp, hpden, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
        have hpqint : (p : ℤ) ∣ (D / kk : ℤ) := by exact_mod_cast hpq
        have h0 : (D / kk : ℤ) ∣ n j0 := by
          simp only [hS, Finset.mem_filter] at hj0
          exact hj0.2
        have hpint : (p : ℤ) ∣ n j0 := hpqint.trans h0
        have hpb : (p : ℤ) ∣ (x.den : ℤ) := Int.natCast_dvd_natCast.mpr hpden
        have hpnum : (p : ℤ) ∣ x.num := by
          have hpbmul : (p : ℤ) ∣ (x.den : ℤ) * (j0 : ℤ) :=
            dvd_mul_of_dvd_left hpb _
          have h := hpint.sub hpbmul
          have hexpr : n j0 = x.num + (x.den : ℤ) * (j0 : ℤ) := by
            simp [hn]
          rw [hexpr] at h
          simpa using h
        have hpabs : p ∣ x.num.natAbs := by
          simpa using Int.natAbs_dvd_natAbs.mpr hpnum
        have h1 : p ∣ Nat.gcd x.num.natAbs x.den :=
          Nat.dvd_gcd hpabs hpden
        rw [x.reduced] at h1
        exact hp.not_dvd_one h1
      have himg : S.image (fun (j : ℕ) => j / (D / kk)) ⊆ Finset.range kk := by
        rw [Finset.image_subset_iff]
        intro j hj
        simp only [hS, Finset.mem_filter, Finset.mem_range] at hj ⊢
        rcases hj with ⟨hj, -⟩
        rw [Nat.div_lt_iff_lt_mul hqpos, Nat.mul_div_cancel' hDvd]
        exact hj
      have hinj : Set.InjOn (fun (j : ℕ) => j / (D / kk)) (↑S) := by
        intro j1 hj1 j2 hj2 heq
        simp only [Finset.mem_coe, hS, Finset.mem_filter, Finset.mem_range] at hj1 hj2
        rcases hj1 with ⟨hj1, hd1⟩
        rcases hj2 with ⟨hj2, hd2⟩
        have hdiffint : ((D / kk : ℕ) : ℤ) ∣
            (x.den : ℤ) * ((j2 : ℤ) - (j1 : ℤ)) := by
          have hexpr : n j2 - n j1 =
              (x.den : ℤ) * ((j2 : ℤ) - (j1 : ℤ)) := by
            simp [hn]
            ring
          have hd : ((D / kk : ℕ) : ℤ) ∣ n j2 - n j1 := hd2.sub hd1
          rw [hexpr] at hd
          exact hd
        rcases le_total j1 j2 with hle | hle
        · have hdvd : (D / kk : ℕ) ∣ x.den * (j2 - j1) := by
            exact_mod_cast hdiffint
          have hmod : j1 ≡ j2 [MOD D / kk] :=
            Nat.modEq_of_dvd (by
              exact_mod_cast ((Nat.Coprime.symm hqcop).dvd_of_dvd_mul_left hdvd))
          exact (Nat.modEq_iff_eq_of_div_eq heq).mp hmod
        · have hdvd : (D / kk : ℕ) ∣ x.den * (j1 - j2) := by
            have hint : ((D / kk : ℕ) : ℤ) ∣
                (x.den : ℤ) * ((j1 : ℤ) - (j2 : ℤ)) := by
              have hexpr : (x.den : ℤ) * ((j1 : ℤ) - (j2 : ℤ)) =
                  -((x.den : ℤ) * ((j2 : ℤ) - (j1 : ℤ))) := by ring
              rw [hexpr]
              exact dvd_neg.mpr hdiffint
            exact_mod_cast hint
          have hmod : j2 ≡ j1 [MOD D / kk] :=
            Nat.modEq_of_dvd (by
              exact_mod_cast ((Nat.Coprime.symm hqcop).dvd_of_dvd_mul_left hdvd))
          exact (Nat.modEq_iff_eq_of_div_eq heq.symm).mp hmod |>.symm
      calc S.card = (S.image (fun (j : ℕ) => j / (D / kk))).card :=
            (Finset.card_image_iff.mpr hinj).symm
        _ ≤ (Finset.range kk).card := Finset.card_le_card himg
        _ = kk := Finset.card_range kk
    calc ((Finset.range D).filter (fun (j : ℕ) =>
        ((x + (j : ℚ)) / (D : ℚ)).den = x.den * kk)).card
        ≤ ((Finset.range D).filter (fun (j : ℕ) => (D / kk : ℤ) ∣ n j)).card :=
          Finset.card_le_card hsub
      _ ≤ kk := hcard
  refine ⟨fun j hj => ⟨k j, hkdiv j, hden j⟩, fun kk hkk => hcount kk hkk, ?_⟩
  set A : Finset ℕ := (Finset.range D).filter (fun (j : ℕ) =>
    ((x + (j : ℚ)) / (D : ℚ)).den ≤ M) with hA
  set T : Finset ℕ := D.divisors.filter (fun kk => x.den * kk ≤ M) with hT
  have hmaps : Set.MapsTo (fun (j : ℕ) => k j) (↑A) (↑T) := by
    intro j hj
    simp only [Finset.mem_coe, hA, Finset.mem_filter, Finset.mem_range, hT,
      Finset.mem_filter] at hj ⊢
    rcases hj with ⟨hj, hle⟩
    refine ⟨hkdiv j, ?_⟩
    rw [← hden j]
    exact hle
  have hcardA : A.card = ∑ kk ∈ T, (A.filter (fun (j : ℕ) => k j = kk)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hbound : ∀ kk ∈ T, (A.filter (fun (j : ℕ) => k j = kk)).card ≤ kk := by
    intro kk hkkT
    have hkkdiv : kk ∈ D.divisors := by
      exact Finset.mem_of_mem_filter kk hkkT
    have hsub : A.filter (fun (j : ℕ) => k j = kk) ⊆
        (Finset.range D).filter (fun (j : ℕ) =>
          ((x + (j : ℚ)) / (D : ℚ)).den = x.den * kk) := by
      intro j hj
      simp only [Finset.mem_filter, hA, Finset.mem_filter, Finset.mem_range] at hj ⊢
      rcases hj with ⟨⟨hj, hle⟩, hkj⟩
      refine ⟨hj, ?_⟩
      rw [hden j, hkj]
    exact (Finset.card_le_card hsub).trans (hcount kk hkkdiv)
  rw [hcardA]
  refine Finset.sum_le_sum fun kk hkkT => ?_
  have hkkdiv : kk ∈ D.divisors := Finset.mem_of_mem_filter kk hkkT
  calc (A.filter (fun (j : ℕ) => k j = kk)).card
      ≤ ((Finset.range D).filter (fun (j : ℕ) =>
          ((x + (j : ℚ)) / (D : ℚ)).den = x.den * kk)).card := by
        refine Finset.card_le_card ?_
        intro j hj
        simp only [Finset.mem_filter, hA, Finset.mem_filter, Finset.mem_range] at hj ⊢
        rcases hj with ⟨⟨hj, hle⟩, hkj⟩
        exact ⟨hj, by rw [hden j, hkj]⟩
    _ ≤ kk := hcount kk hkkdiv
