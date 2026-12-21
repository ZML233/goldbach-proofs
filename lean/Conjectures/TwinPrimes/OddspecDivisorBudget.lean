import Mathlib

open Polynomial Finset

theorem Conjectures.TwinPrimes.OddspecDivisorBudget : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let divs := fun H : Polynomial F =>
        (Finset.range (H.natDegree + 1)).biUnion fun k =>
          ((Finset.univ : Finset (Fin k → F)).image (mkM k)).filter (fun B => B ∣ H)
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ H : Polynomial F, H ≠ 0 →
        ((divs H).card : ℝ) ≤ C * q^(ε * (H.natDegree : ℝ))) := by
  classical
  intro F _ _ hOdd q mkV mkM divs ε hε
  have hcard2 : 2 ≤ Fintype.card F := Fintype.one_lt_card.nat_succ_le
  have hcard_ne2 : Fintype.card F ≠ 2 := by
    intro h2
    rw [h2] at hOdd
    obtain ⟨m, hm⟩ := hOdd
    omega
  have hcard3 : 3 ≤ Fintype.card F := by omega
  have hq3 : (3 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ).mpr hcard3)
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hmkV_coeff : ∀ (k : ℕ) (c : Fin k → F) (n : ℕ), k ≤ n → (mkV k c).coeff n = 0 := by
    intro k c n hn
    unfold mkV
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_C_mul_X_pow]
    have hne : n ≠ (i : ℕ) := by omega
    simp [hne]
  have hmkM_natDegree : ∀ (k : ℕ) (c : Fin k → F), (mkM k c).natDegree = k := by
    intro k c
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro n hn
      unfold mkM
      rw [coeff_add, coeff_X_pow]
      simp [hn.ne', hmkV_coeff k c n hn.le]
    · apply le_natDegree_of_ne_zero
      unfold mkM
      rw [coeff_add, coeff_X_pow]
      simp [hmkV_coeff k c k le_rfl]
  have hmkM_monic : ∀ (k : ℕ) (c : Fin k → F), (mkM k c).Monic := by
    intro k c
    rw [Monic.def, leadingCoeff, hmkM_natDegree k c]
    unfold mkM
    rw [coeff_add, coeff_X_pow]
    simp [hmkV_coeff k c k le_rfl]
  have hmonic_eq : ∀ P : Polynomial F, P.Monic →
      mkM P.natDegree (fun i : Fin P.natDegree => P.coeff (i : ℕ)) = P := by
    intro P hP
    ext n
    unfold mkM mkV
    rw [coeff_add, coeff_X_pow, finsetSum_coeff]
    rcases lt_trichotomy n P.natDegree with hn | rfl | hn
    · simp only [hn.ne, ite_false, zero_add]
      have hite : ∀ i : Fin P.natDegree,
          (C (P.coeff (i : ℕ)) * X ^ (i : ℕ)).coeff n =
            if (⟨n, hn⟩ : Fin P.natDegree) = i then P.coeff n else 0 := by
        intro i
        rw [coeff_C_mul_X_pow]
        by_cases hni : n = (i : ℕ)
        · simp only [hni, ite_true]
        · have hi : (⟨n, hn⟩ : Fin P.natDegree) ≠ i := fun h => hni (congrArg Fin.val h)
          simp only [hni, hi, ite_false]
      simp_rw [hite]
      simp
    · simp only [ite_true, show P.coeff P.natDegree = P.leadingCoeff from rfl, hP.leadingCoeff]
      have hzero : (∑ i : Fin P.natDegree,
          (C (P.coeff (i : ℕ)) * X ^ (i : ℕ)).coeff P.natDegree) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [coeff_C_mul_X_pow]
        simp [show P.natDegree ≠ (i : ℕ) by omega]
      rw [hzero, add_zero]
    · simp only [hn.ne', ite_false, coeff_eq_zero_of_natDegree_lt hn, zero_add]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [coeff_C_mul_X_pow]
      simp [show n ≠ (i : ℕ) by omega]
  have hqε_gt1 : 1 < q ^ ε := Real.one_lt_rpow hq1 hε
  let δ : ℝ := q ^ ε - 1
  have hδ : 0 < δ := sub_pos.mpr hqε_gt1
  obtain ⟨d0, hd0⟩ := exists_nat_gt (1 / δ)
  let D₀ : ℕ := max d0 1
  have hD₀_ge1 : 1 ≤ D₀ := le_max_right d0 1
  have hD₀_δ : 1 ≤ (D₀ : ℝ) * δ := by
    have hd0_le : (d0 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast le_max_left d0 1
    have h1δ : 1 / δ < (D₀ : ℝ) := lt_of_lt_of_le hd0 hd0_le
    exact (div_lt_iff₀ hδ).mp h1δ |>.le
  have hqD₀ : (2 : ℝ) ≤ q ^ (ε * (D₀ : ℝ)) := by
    have hbern : 1 + (D₀ : ℝ) * δ ≤ (1 + δ) ^ D₀ := one_add_mul_le_pow (by linarith) D₀
    have h1δ : 1 + δ = q ^ ε := by simp [δ]
    rw [h1δ, ← Real.rpow_natCast (q ^ ε) D₀, ← Real.rpow_mul hq0.le] at hbern
    linarith
  let M₀ : ℝ := max (1 / δ) 1
  have hM₀_ge1 : 1 ≤ M₀ := le_max_right _ _
  have hM₀_δ : 1 ≤ M₀ * δ := by
    have h1 : 1 / δ ≤ M₀ := le_max_left _ _
    calc (1 : ℝ) = (1 / δ) * δ := by field_simp [hδ.ne']
      _ ≤ M₀ * δ := mul_le_mul_of_nonneg_right h1 hδ.le
  have hM₀_bound : ∀ e : ℕ, (e : ℝ) + 1 ≤ M₀ * q ^ (ε * (e : ℝ)) := by
    intro e
    have hbern : 1 + (e : ℝ) * δ ≤ (1 + δ) ^ e := one_add_mul_le_pow (by linarith) e
    have h1δ : 1 + δ = q ^ ε := by simp [δ]
    rw [h1δ, ← Real.rpow_natCast (q ^ ε) e, ← Real.rpow_mul hq0.le] at hbern
    have hmul : M₀ * (1 + (e : ℝ) * δ) ≤ M₀ * q ^ (ε * (e : ℝ)) :=
      mul_le_mul_of_nonneg_left hbern (by linarith)
    have hlin : (e : ℝ) + 1 ≤ M₀ * (1 + (e : ℝ) * δ) := by
      calc (e : ℝ) + 1 = 1 + (e : ℝ) * 1 := by ring
        _ ≤ M₀ + (e : ℝ) * (M₀ * δ) := add_le_add hM₀_ge1 (mul_le_mul_of_nonneg_left hM₀_δ (Nat.cast_nonneg e))
        _ = M₀ * (1 + (e : ℝ) * δ) := by ring
    exact hlin.trans hmul
  let smallMonics : Finset (Polynomial F) :=
    (Finset.range D₀).biUnion fun k => (Finset.univ : Finset (Fin k → F)).image (mkM k)
  let C : ℝ := M₀ ^ smallMonics.card
  have hC1 : 1 ≤ C := one_le_pow₀ hM₀_ge1
  refine ⟨C, by linarith, fun H hH => ?_⟩
  let S := UniqueFactorizationMonoid.normalizedFactors H
  let T := S.toFinset
  have hB_props : ∀ B ∈ divs H, B.Monic ∧ B ∣ H := by
    intro B hB
    unfold divs at hB
    rw [Finset.mem_biUnion] at hB
    rcases hB with ⟨k, _, hkB⟩
    rw [Finset.mem_filter, Finset.mem_image] at hkB
    rcases hkB.1 with ⟨c, _, rfl⟩
    exact ⟨hmkM_monic k c, hkB.2⟩
  let enc : Polynomial F → (T → ℕ) := fun B P =>
    (UniqueFactorizationMonoid.normalizedFactors B).count P.1
  let box : Finset (T → ℕ) := Fintype.piFinset fun P => Finset.range (S.count P.1 + 1)
  have henc_maps : Set.MapsTo enc (divs H : Set (Polynomial F)) (box : Set (T → ℕ)) := by
    intro B hB
    obtain ⟨hBmon, hBdvd⟩ := hB_props B hB
    have hBle : UniqueFactorizationMonoid.normalizedFactors B ≤ S :=
      (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hBmon.ne_zero hH).mp hBdvd
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro P
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Multiset.count_le_of_le P.1 hBle
  have henc_inj : Set.InjOn enc (divs H : Set (Polynomial F)) := by
    intro B₁ hB₁ B₂ hB₂ hEq
    obtain ⟨hB₁mon, hB₁dvd⟩ := hB_props B₁ hB₁
    obtain ⟨hB₂mon, hB₂dvd⟩ := hB_props B₂ hB₂
    have hle₁ : UniqueFactorizationMonoid.normalizedFactors B₁ ≤ S :=
      (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hB₁mon.ne_zero hH).mp hB₁dvd
    have hle₂ : UniqueFactorizationMonoid.normalizedFactors B₂ ≤ S :=
      (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hB₂mon.ne_zero hH).mp hB₂dvd
    have hnf_eq : UniqueFactorizationMonoid.normalizedFactors B₁ =
        UniqueFactorizationMonoid.normalizedFactors B₂ := by
      rw [Multiset.ext]
      intro P
      by_cases hPT : P ∈ T
      · exact congr_fun hEq ⟨P, hPT⟩
      · have hS0 : S.count P = 0 := Multiset.count_eq_zero.mpr (by simpa [T] using hPT)
        have h1 : (UniqueFactorizationMonoid.normalizedFactors B₁).count P = 0 :=
          Nat.eq_zero_of_le_zero ((Multiset.count_le_of_le P hle₁).trans hS0.le)
        have h2 : (UniqueFactorizationMonoid.normalizedFactors B₂).count P = 0 :=
          Nat.eq_zero_of_le_zero ((Multiset.count_le_of_le P hle₂).trans hS0.le)
        rw [h1, h2]
    have hprod₁ : (UniqueFactorizationMonoid.normalizedFactors B₁).prod = B₁ := by
      have h := leadingCoeff_mul_prod_normalizedFactors B₁
      rw [hB₁mon.leadingCoeff, map_one, one_mul] at h
      exact h
    have hprod₂ : (UniqueFactorizationMonoid.normalizedFactors B₂).prod = B₂ := by
      have h := leadingCoeff_mul_prod_normalizedFactors B₂
      rw [hB₂mon.leadingCoeff, map_one, one_mul] at h
      exact h
    rw [← hprod₁, ← hprod₂, hnf_eq]
  have hcard_le : (divs H).card ≤ ∏ P ∈ T, (S.count P + 1) := by
    calc (divs H).card ≤ box.card := Finset.card_le_card_of_injOn enc henc_maps henc_inj
      _ = ∏ P : T, (Finset.range (S.count P.1 + 1)).card := Fintype.card_piFinset _
      _ = ∏ P : T, (S.count P.1 + 1) := by simp
      _ = ∏ P ∈ T, (S.count P + 1) := Finset.prod_coe_sort T (fun P => S.count P + 1)
  have hT_props : ∀ P ∈ T, Irreducible P ∧ P.Monic ∧ 1 ≤ P.natDegree := by
    intro P hPT
    have hPS : P ∈ S := Multiset.mem_toFinset.mp hPT
    obtain ⟨hPirr, hPmon, _⟩ := (Polynomial.mem_normalizedFactors_iff hH).mp hPS
    exact ⟨hPirr, hPmon, hPirr.natDegree_pos⟩
  have hdeg_eq : H.natDegree = ∑ P ∈ T, S.count P * P.natDegree := by
    have h1 := (Polynomial.sum_natDegree_normalizedFactors H).symm
    have h2 : (S.map natDegree).sum = ∑ P ∈ T, S.count P * P.natDegree := by
      simpa [T, smul_eq_mul] using Finset.sum_multiset_map_count S natDegree
    exact h1.trans h2
  have hterm_bd : ∀ P ∈ T, ((S.count P + 1 : ℕ) : ℝ) ≤
      (if P.natDegree < D₀ then M₀ else 1) * q ^ (ε * ((S.count P * P.natDegree : ℕ) : ℝ)) := by
    intro P hPT
    obtain ⟨_, _, hPdeg⟩ := hT_props P hPT
    let e := S.count P
    change ((e + 1 : ℕ) : ℝ) ≤ (if P.natDegree < D₀ then M₀ else 1) *
      q ^ (ε * ((e * P.natDegree : ℕ) : ℝ))
    by_cases hlt : P.natDegree < D₀
    · simp only [hlt, ite_true]
      have h1 : ((e + 1 : ℕ) : ℝ) ≤ M₀ * q ^ (ε * (e : ℝ)) := by
        simpa [Nat.cast_add, Nat.cast_one] using hM₀_bound e
      have hexp_le : (e : ℝ) ≤ ((e * P.natDegree : ℕ) : ℝ) := by
        have hnat : e ≤ e * P.natDegree := Nat.le_mul_of_pos_right e hPdeg
        exact_mod_cast hnat
      have hq_mono : q ^ (ε * (e : ℝ)) ≤ q ^ (ε * ((e * P.natDegree : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hq1.le (mul_le_mul_of_nonneg_left hexp_le hε.le)
      exact h1.trans (mul_le_mul_of_nonneg_left hq_mono (by linarith))
    · simp only [hlt, ite_false, one_mul]
      have hge : D₀ ≤ P.natDegree := Nat.le_of_not_lt hlt
      have h2_pow : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by
        clear hlt hge hPT
        induction e with
        | zero => norm_num
        | succ n ih =>
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
            have hpow2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
            rw [hpow2]
            push_cast at ih ⊢
            linarith
      have hbase : (2 : ℝ) ≤ q ^ (ε * (P.natDegree : ℝ)) := by
        refine hqD₀.trans (Real.rpow_le_rpow_of_exponent_le hq1.le ?_)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hge) hε.le
      have hpow : (2 : ℝ) ^ e ≤ (q ^ (ε * (P.natDegree : ℝ))) ^ e :=
        pow_le_pow_left₀ (by norm_num) hbase e
      have hrpow : (q ^ (ε * (P.natDegree : ℝ))) ^ e = q ^ (ε * ((e * P.natDegree : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast (q ^ (ε * (P.natDegree : ℝ))) e, ← Real.rpow_mul hq0.le]
        congr 1
        push_cast
        ring
      exact h2_pow.trans (hpow.trans_eq hrpow)
  have hcast_le : ((divs H).card : ℝ) ≤ ∏ P ∈ T, ((S.count P + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard_le
  have hprod_le : (∏ P ∈ T, ((S.count P + 1 : ℕ) : ℝ)) ≤
      (∏ P ∈ T, if P.natDegree < D₀ then M₀ else 1) *
      (∏ P ∈ T, q ^ (ε * ((S.count P * P.natDegree : ℕ) : ℝ))) := by
    rw [← Finset.prod_mul_distrib]
    have hgen : ∀ U : Finset (Polynomial F), U ⊆ T →
        ∏ P ∈ U, ((S.count P + 1 : ℕ) : ℝ) ≤
        ∏ P ∈ U, (if P.natDegree < D₀ then M₀ else 1) *
          q ^ (ε * ((S.count P * P.natDegree : ℕ) : ℝ)) := by
      intro U hU
      induction U using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
          rw [Finset.prod_insert has, Finset.prod_insert has]
          have ha : ((S.count a + 1 : ℕ) : ℝ) ≤
              (if a.natDegree < D₀ then M₀ else 1) * q ^ (ε * ((S.count a * a.natDegree : ℕ) : ℝ)) :=
            hterm_bd a (hU (Finset.mem_insert_self a s))
          have hs_ih := ih (Finset.Subset.trans (Finset.subset_insert a s) hU)
          exact mul_le_mul ha hs_ih (Finset.prod_nonneg fun _ _ => by positivity)
            (by split_ifs <;> positivity)
    exact hgen T Finset.Subset.rfl
  have hsmall_sub : T.filter (fun P => P.natDegree < D₀) ⊆ smallMonics := by
    intro P hP
    rw [Finset.mem_filter] at hP
    obtain ⟨_, hPmon, _⟩ := hT_props P hP.1
    rw [Finset.mem_biUnion]
    refine ⟨P.natDegree, Finset.mem_range.mpr hP.2, Finset.mem_image.mpr ?_⟩
    exact ⟨fun i => P.coeff (i : ℕ), Finset.mem_univ _, hmonic_eq P hPmon⟩
  have hM_prod : (∏ P ∈ T, if P.natDegree < D₀ then M₀ else 1) ≤ C := by
    have hfilt : (∏ P ∈ T, if P.natDegree < D₀ then M₀ else 1) =
        ∏ _P ∈ T.filter (fun P : Polynomial F => P.natDegree < D₀), M₀ :=
      (Finset.prod_filter (fun P : Polynomial F => P.natDegree < D₀) (fun _ => M₀)).symm
    rw [hfilt, Finset.prod_const]
    exact pow_le_pow_right₀ hM₀_ge1 (Finset.card_le_card hsmall_sub)
  have hq_prod : (∏ P ∈ T, q ^ (ε * ((S.count P * P.natDegree : ℕ) : ℝ))) =
      q ^ (ε * (H.natDegree : ℝ)) := by
    have hpow_sum : ∀ (U : Finset (Polynomial F)) (g : Polynomial F → ℝ),
        (∏ P ∈ U, q ^ g P) = q ^ (∑ P ∈ U, g P) := by
      intro U g
      induction U using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
          rw [Finset.prod_insert has, Finset.sum_insert has, ih, Real.rpow_add hq0]
    rw [hpow_sum, ← Finset.mul_sum]
    congr 2
    rw [hdeg_eq]
    push_cast
    rfl
  calc ((divs H).card : ℝ) ≤ ∏ P ∈ T, ((S.count P + 1 : ℕ) : ℝ) := hcast_le
    _ ≤ (∏ P ∈ T, if P.natDegree < D₀ then M₀ else 1) *
          (∏ P ∈ T, q ^ (ε * ((S.count P * P.natDegree : ℕ) : ℝ))) := hprod_le
    _ ≤ C * q ^ (ε * (H.natDegree : ℝ)) := by
          rw [hq_prod]
          exact mul_le_mul_of_nonneg_right hM_prod (Real.rpow_nonneg hq0.le _)
