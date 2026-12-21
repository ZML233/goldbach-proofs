import Mathlib

open Polynomial Finset

theorem Conjectures.TwinPrimes.OddpairLargeFactorTail : (by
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
      let smooth := fun (T K : Polynomial F) => K ∣ T^K.natDegree
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (n b : ℕ) (T h : Polynomial F), T.Monic → T.natDegree ≤ n → h.natDegree ≤ 2*n → b ≤ n →
          (∑ k ∈ Finset.Icc b n,
            ∑ x ∈ (Finset.univ : Finset (Fin k → F)).filter (fun x => smooth T (mkM _ x)),
            ∑ y : Fin (n-k) → F,
              let Z := T * mkM _ x * mkM _ y - h
              if Z = 0 then (0:ℝ) else ((divs Z).card : ℝ)) ≤
            C * q^(((n-b : ℕ) : ℝ) + ε*(n : ℝ))) := by
  classical
  intro F _ _ hodd q mkV mkM divs smooth ε hε
  have hcard3 : 3 ≤ Fintype.card F := by
    have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card (α := F)
    rcases Nat.even_or_odd (Fintype.card F) with hev | _
    · exact absurd hev (Nat.not_even_iff_odd.mpr hodd)
    · have hne2 : Fintype.card F ≠ 2 := by
        intro h2eq
        rw [h2eq] at hodd
        exact (by decide : ¬ Odd 2) hodd
      omega
  have hq3 : (3 : ℝ) ≤ q := by
    dsimp [q]
    exact_mod_cast hcard3
  have hq1 : (1 : ℝ) < q := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hmkV_deg : ∀ (k : ℕ) (x : Fin k → F), (mkV k x).degree < (k : WithBot ℕ) := by
    intro k x
    refine (degree_sum_le _ _).trans_lt ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun i _ =>
      (degree_C_mul_X_pow_le (i : ℕ) (x i)).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)
  have hmkM_monic : ∀ (k : ℕ) (x : Fin k → F), (mkM k x).Monic := fun k x =>
    (monic_X_pow k).add_of_left ((hmkV_deg k x).trans_eq (degree_X_pow k).symm)
  have hmkM_natDeg : ∀ (k : ℕ) (x : Fin k → F), (mkM k x).natDegree = k := fun k x => by
    unfold mkM
    rw [natDegree_add_eq_left_of_degree_lt ((hmkV_deg k x).trans_eq (degree_X_pow k).symm),
      natDegree_X_pow]
  have hmkV_coeff : ∀ (k : ℕ) (x : Fin k → F) (j : Fin k), (mkV k x).coeff (j : ℕ) = x j := by
    intro k x j
    unfold mkV
    rw [finsetSum_coeff, Finset.sum_eq_single j]
    · rw [coeff_C_mul_X_pow]
      simp
    · intro i _ hij
      rw [coeff_C_mul_X_pow]
      simp [(Fin.val_ne_of_ne hij).symm]
    · intro hmem
      exact (hmem (Finset.mem_univ j)).elim
  have hmkM_inj : ∀ k : ℕ, Function.Injective (mkM k) := by
    intro k x₁ x₂ h
    ext j
    have hV : mkV k x₁ = mkV k x₂ := by
      have h' : Polynomial.X ^ k + mkV k x₁ = Polynomial.X ^ k + mkV k x₂ := h
      exact add_left_cancel h'
    rw [← hmkV_coeff k x₁ j, ← hmkV_coeff k x₂ j, hV]
  have h_eq_mkM : ∀ P : Polynomial F, P.Monic →
      P = mkM P.natDegree (fun i => P.coeff (i : ℕ)) := by
    intro P hP
    ext n
    by_cases hlt : n < P.natDegree
    · let j : Fin P.natDegree := ⟨n, hlt⟩
      unfold mkM
      rw [coeff_add, coeff_X_pow]
      simp only [hlt.ne, ite_false, zero_add]
      exact (hmkV_coeff P.natDegree (fun i => P.coeff (i : ℕ)) j).symm
    · have hV0 : (mkV P.natDegree (fun i => P.coeff (i : ℕ))).coeff n = 0 := by
        apply coeff_eq_zero_of_degree_lt
        exact (hmkV_deg P.natDegree _).trans_le (WithBot.coe_le_coe.mpr (le_of_not_gt hlt))
      unfold mkM
      rw [coeff_add, hV0, add_zero, coeff_X_pow]
      by_cases heq : n = P.natDegree
      · subst heq
        simp only [ite_true]
        exact hP.coeff_natDegree
      · have hgt : P.natDegree < n := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
        simp only [heq, ite_false]
        exact coeff_eq_zero_of_natDegree_lt hgt
  have h_monic_of_assoc : ∀ A B : Polynomial F, A.Monic → B.Monic → Associated A B → A = B := by
    intro A B hA hB ⟨u, hu⟩
    have hu_deg : (u : Polynomial F).natDegree = 0 := natDegree_eq_zero_of_isUnit u.isUnit
    have hu_eq : (u : Polynomial F) = Polynomial.C ((u : Polynomial F).coeff 0) :=
      eq_C_of_natDegree_eq_zero hu_deg
    have hlc : A.leadingCoeff * ((u : Polynomial F).coeff 0) = B.leadingCoeff := by
      have hmul := congrArg Polynomial.leadingCoeff hu
      rw [leadingCoeff_mul, hu_eq, leadingCoeff_C] at hmul
      exact hmul
    rw [hA.leadingCoeff, hB.leadingCoeff, one_mul] at hlc
    rw [← hu, hu_eq, hlc, map_one, mul_one]
  have h_deg_of_assoc : ∀ A B : Polynomial F, A ≠ 0 → Associated A B → A.natDegree = B.natDegree := by
    intro A B hA ⟨u, hu⟩
    have hu_deg : (u : Polynomial F).natDegree = 0 := natDegree_eq_zero_of_isUnit u.isUnit
    rw [← hu, natDegree_mul hA u.ne_zero, hu_deg, add_zero]
  have h_irr_pos : ∀ p : Polynomial F, Irreducible p → 1 ≤ p.natDegree := by
    intro p hp
    by_contra! h0
    have hdeg0 : p.natDegree = 0 := by omega
    have hC := eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : p.coeff 0 ≠ 0 := by
      intro h00
      rw [h00, map_zero] at hC
      exact hp.ne_zero hC
    exact hp.not_isUnit (hC ▸ isUnit_C.mpr (Ne.isUnit hc0))
  have h_mem_nf_monic : ∀ Z p : Polynomial F,
      p ∈ UniqueFactorizationMonoid.normalizedFactors Z → p.Monic := by
    intro Z p hp
    have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp
    have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor p hp
    have hmon : (normalize p).Monic := monic_normalize hirr.ne_zero
    rwa [hnorm] at hmon
  have h_map_sum : ∀ M : Multiset (Polynomial F),
      (M.map Polynomial.natDegree).sum = ∑ p ∈ M.toFinset, M.count p * p.natDegree := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | @cons a M ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.toFinset_cons]
      by_cases ha : a ∈ M.toFinset
      · rw [Finset.insert_eq_of_mem ha, ← Finset.add_sum_erase _ _ ha,
          ← Finset.add_sum_erase M.toFinset (fun p => (a ::ₘ M).count p * p.natDegree) ha]
        have h1 : (a ::ₘ M).count a = M.count a + 1 := by simp
        have h2 : ∑ x ∈ M.toFinset.erase a, (a ::ₘ M).count x * x.natDegree =
            ∑ x ∈ M.toFinset.erase a, M.count x * x.natDegree := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
        rw [h1, h2]
        ring
      · rw [Finset.sum_insert ha]
        have h0 : M.count a = 0 := Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ha)
        have h1 : (a ::ₘ M).count a = 1 := by simp [h0]
        have h2 : ∑ x ∈ M.toFinset, (a ::ₘ M).count x * x.natDegree =
            ∑ x ∈ M.toFinset, M.count x * x.natDegree := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne : x ≠ a := fun h => ha (h ▸ hx)
          rw [Multiset.count_cons_of_ne hne]
        rw [h1, h2, one_mul]
  have h_nf_inj : ∀ Z : Polynomial F, Z ≠ 0 →
      Set.InjOn (fun B : Polynomial F => UniqueFactorizationMonoid.normalizedFactors B)
        (divs Z : Set (Polynomial F)) := by
    intro Z _ B₁ hB₁ B₂ hB₂ heq
    dsimp only at heq
    have hm₁ : B₁.Monic := by
      rcases Finset.mem_biUnion.mp hB₁ with ⟨k, _, hk⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hk).1 with ⟨x, _, rfl⟩
      exact hmkM_monic k x
    have hm₂ : B₂.Monic := by
      rcases Finset.mem_biUnion.mp hB₂ with ⟨k, _, hk⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hk).1 with ⟨x, _, rfl⟩
      exact hmkM_monic k x
    have ha₁ := UniqueFactorizationMonoid.prod_normalizedFactors hm₁.ne_zero
    have ha₂ := UniqueFactorizationMonoid.prod_normalizedFactors hm₂.ne_zero
    rw [heq] at ha₁
    exact h_monic_of_assoc B₁ B₂ hm₁ hm₂ (ha₁.symm.trans ha₂)
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  have htend : Filter.Tendsto (fun d : ℕ => q ^ (δ * (d : ℝ))) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun d : ℕ => δ * (d : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hδ tendsto_natCast_atTop_atTop
    exact (tendsto_rpow_atTop_of_base_gt_one q hq1).comp h1
  obtain ⟨D₀, hD₀⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (2 : ℝ))
  let AllSmall : Finset (Polynomial F) :=
    (Finset.range D₀).biUnion fun d => (Finset.univ : Finset (Fin d → F)).image (mkM d)
  let r₀ : ℝ := q ^ δ - 1
  have hr₀ : 0 < r₀ := sub_pos.mpr (Real.one_lt_rpow hq1 hδ)
  let M₀ : ℝ := 1 + 1 / r₀
  have hM₀_ge : 1 ≤ M₀ := by
    dsimp [M₀]
    linarith [one_div_pos.mpr hr₀]
  have hM₀_bound : ∀ e : ℕ, (e : ℝ) + 1 ≤ M₀ * q ^ (δ * (e : ℝ)) := by
    intro e
    have hbern : 1 + (e : ℝ) * r₀ ≤ (1 + r₀) ^ e :=
      one_add_mul_le_pow (by linarith) e
    have hpow : (1 + r₀) ^ e = q ^ (δ * (e : ℝ)) := by
      have h1r : 1 + r₀ = q ^ δ := by dsimp [r₀]; ring
      rw [h1r, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    have hlin : (e : ℝ) + 1 ≤ M₀ * (1 + (e : ℝ) * r₀) := by
      dsimp [M₀]
      have hpos : 0 < 1 / r₀ := one_div_pos.mpr hr₀
      have hmul : (1 / r₀) * (e : ℝ) * r₀ = (e : ℝ) := by
        rw [mul_assoc, mul_comm (e : ℝ) r₀, ← mul_assoc, one_div_mul_cancel hr₀.ne', one_mul]
      nlinarith [mul_nonneg (Nat.cast_nonneg e) hr₀.le]
    exact hlin.trans (mul_le_mul_of_nonneg_left (hbern.trans_eq hpow) (by linarith))
  let C₁ : ℝ := M₀ ^ AllSmall.card
  have hC₁ : 0 < C₁ := pow_pos (by linarith) _
  have h_div_budget : ∀ Z : Polynomial F, Z ≠ 0 →
      ((divs Z).card : ℝ) ≤ C₁ * q ^ (δ * (Z.natDegree : ℝ)) := by
    intro Z hZ
    set M := UniqueFactorizationMonoid.normalizedFactors Z
    set S := M.toFinset
    let f : Polynomial F → ((p : S) → Fin (M.count p.1 + 1)) := fun B p =>
      if hBm : B ∈ divs Z then
        ⟨(UniqueFactorizationMonoid.normalizedFactors B).count p.1, by
          have hB : B ∣ Z := by
            rcases Finset.mem_biUnion.mp hBm with ⟨_, _, hk⟩
            exact (Finset.mem_filter.mp hk).2
          have hmB : B ≠ 0 := by
            rcases Finset.mem_biUnion.mp hBm with ⟨k, _, hk⟩
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hk).1 with ⟨x, _, rfl⟩
            exact (hmkM_monic k x).ne_zero
          have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hmB hZ).mp hB
          exact Nat.lt_succ_of_le (Multiset.count_le_of_le p.1 hle)⟩
      else ⟨0, Nat.succ_pos _⟩
    have hinj : Set.InjOn f (divs Z : Set (Polynomial F)) := by
      intro B₁ hB₁ B₂ hB₂ hab
      apply h_nf_inj Z hZ hB₁ hB₂
      ext p
      have hd₁ : B₁ ∣ Z := by
        rcases Finset.mem_biUnion.mp hB₁ with ⟨_, _, hk⟩
        exact (Finset.mem_filter.mp hk).2
      have hd₂ : B₂ ∣ Z := by
        rcases Finset.mem_biUnion.mp hB₂ with ⟨_, _, hk⟩
        exact (Finset.mem_filter.mp hk).2
      have hm₁ : B₁ ≠ 0 := by
        rcases Finset.mem_biUnion.mp hB₁ with ⟨k, _, hk⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hk).1 with ⟨x, _, rfl⟩
        exact (hmkM_monic k x).ne_zero
      have hm₂ : B₂ ≠ 0 := by
        rcases Finset.mem_biUnion.mp hB₂ with ⟨k, _, hk⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hk).1 with ⟨x, _, rfl⟩
        exact (hmkM_monic k x).ne_zero
      have hle₁ := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hm₁ hZ).mp hd₁
      have hle₂ := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hm₂ hZ).mp hd₂
      by_cases hp : p ∈ S
      · have hval := congrArg Fin.val (congrFun hab ⟨p, hp⟩)
        simp only [f, Finset.mem_coe.mp hB₁, Finset.mem_coe.mp hB₂, dite_true, Fin.val_mk] at hval
        exact hval
      · have h0 : M.count p = 0 := Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hp)
        have h1 := Nat.eq_zero_of_le_zero ((Multiset.count_le_of_le p hle₁).trans_eq h0)
        have h2 := Nat.eq_zero_of_le_zero ((Multiset.count_le_of_le p hle₂).trans_eq h0)
        exact h1.trans h2.symm
    have hcard_le : (divs Z).card ≤ ∏ p ∈ S, (M.count p + 1) := by
      calc (divs Z).card
          ≤ Fintype.card ((p : S) → Fin (M.count p.1 + 1)) :=
            Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
        _ = ∏ p : S, (M.count p.1 + 1) := by simp [Fintype.card_pi]
        _ = ∏ p ∈ S, (M.count p + 1) := by
            rw [← Finset.prod_coe_sort S]
    have hprod_natDeg : ∑ p ∈ S, M.count p * p.natDegree = Z.natDegree := by
      have haZ := UniqueFactorizationMonoid.prod_normalizedFactors hZ
      have hnz : (0 : Polynomial F) ∉ M := UniqueFactorizationMonoid.zero_notMem_normalizedFactors Z
      have hdegZ : M.prod.natDegree = Z.natDegree :=
        h_deg_of_assoc M.prod Z (Multiset.prod_ne_zero hnz) haZ
      rw [← hdegZ, natDegree_multiset_prod _ hnz, h_map_sum M]
    have hcast : ((divs Z).card : ℝ) ≤ ∏ p ∈ S, ((M.count p : ℝ) + 1) := by
      have := (Nat.cast_le (α := ℝ)).mpr hcard_le
      push_cast at this
      exact this
    let S_small := S.filter (fun p => p.natDegree < D₀)
    let S_large := S.filter (fun p => ¬ p.natDegree < D₀)
    have hsplit_prod : ∏ p ∈ S, ((M.count p : ℝ) + 1) =
        (∏ p ∈ S_small, ((M.count p : ℝ) + 1)) * ∏ p ∈ S_large, ((M.count p : ℝ) + 1) :=
      (Finset.prod_filter_mul_prod_filter_not S (fun p => p.natDegree < D₀) _).symm
    have hsmall_sub : S_small ⊆ AllSmall := by
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hp_deg := (Finset.mem_filter.mp hp).2
      have hp_mon := h_mem_nf_monic Z p (Multiset.mem_toFinset.mp hpS)
      refine Finset.mem_biUnion.mpr ⟨p.natDegree, Finset.mem_range.mpr hp_deg,
        Finset.mem_image.mpr ⟨fun i => p.coeff (i : ℕ), Finset.mem_univ _,
          (h_eq_mkM p hp_mon).symm⟩⟩
    have hsmall_bd : ∏ p ∈ S_small, ((M.count p : ℝ) + 1) ≤
        C₁ * ∏ p ∈ S_small, q ^ (δ * ((M.count p * p.natDegree : ℕ) : ℝ)) := by
      calc ∏ p ∈ S_small, ((M.count p : ℝ) + 1)
          ≤ ∏ p ∈ S_small, (M₀ * q ^ (δ * ((M.count p * p.natDegree : ℕ) : ℝ))) := by
            refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
            have hp_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p
              (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
            have hp_pos : 1 ≤ p.natDegree := h_irr_pos p hp_irr
            have hle_deg : (M.count p : ℝ) ≤ ((M.count p * p.natDegree : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_mul_of_pos_right (M.count p) hp_pos
            exact (hM₀_bound (M.count p)).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hq1.le (mul_le_mul_of_nonneg_left hle_deg hδ.le))
              (by linarith))
        _ = (∏ _p ∈ S_small, M₀) * ∏ p ∈ S_small, q ^ (δ * ((M.count p * p.natDegree : ℕ) : ℝ)) :=
            Finset.prod_mul_distrib
        _ ≤ C₁ * ∏ p ∈ S_small, q ^ (δ * ((M.count p * p.natDegree : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => by positivity)
            rw [Finset.prod_const]
            exact pow_le_pow_right₀ hM₀_ge (Finset.card_le_card hsmall_sub)
    have hlarge_bd : ∏ p ∈ S_large, ((M.count p : ℝ) + 1) ≤
        ∏ p ∈ S_large, q ^ (δ * ((M.count p * p.natDegree : ℕ) : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
      have hp_ge : D₀ ≤ p.natDegree := le_of_not_gt (Finset.mem_filter.mp hp).2
      have h2le : (2 : ℝ) ≤ q ^ (δ * (p.natDegree : ℝ)) :=
        (hD₀ D₀ le_rfl).trans (Real.rpow_le_rpow_of_exponent_le hq1.le
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp_ge) hδ.le))
      have h2e : ((M.count p : ℝ) + 1) ≤ (2 : ℝ) ^ (M.count p) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := M.count p))
      calc ((M.count p : ℝ) + 1)
          ≤ (2 : ℝ) ^ (M.count p) := h2e
        _ ≤ (q ^ (δ * (p.natDegree : ℝ))) ^ (M.count p) :=
            pow_le_pow_left₀ (by norm_num) h2le _
        _ = q ^ (δ * ((M.count p * p.natDegree : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
            push_cast
            ring_nf
    calc ((divs Z).card : ℝ)
        ≤ ∏ p ∈ S, ((M.count p : ℝ) + 1) := hcast
      _ = (∏ p ∈ S_small, ((M.count p : ℝ) + 1)) * ∏ p ∈ S_large, ((M.count p : ℝ) + 1) := hsplit_prod
      _ ≤ (C₁ * ∏ p ∈ S_small, q ^ (δ * ((M.count p * p.natDegree : ℕ) : ℝ))) *
            ∏ p ∈ S_large, q ^ (δ * ((M.count p * p.natDegree : ℕ) : ℝ)) :=
          mul_le_mul hsmall_bd hlarge_bd (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
      _ = C₁ * ((∏ p ∈ S_small, q ^ (δ * ((M.count p * p.natDegree : ℕ) : ℝ))) *
            ∏ p ∈ S_large, q ^ (δ * ((M.count p * p.natDegree : ℕ) : ℝ))) := by ring
      _ = C₁ * ∏ p ∈ S, q ^ (δ * ((M.count p * p.natDegree : ℕ) : ℝ)) := by
          rw [Finset.prod_filter_mul_prod_filter_not]
      _ = C₁ * q ^ (δ * (Z.natDegree : ℝ)) := by
          congr 1
          rw [← hprod_natDeg]
          clear hcard_le hcast hsmall_bd hlarge_bd hsplit_prod
          induction S using Finset.induction_on with
          | empty => simp
          | @insert p S' hpS' ih =>
            rw [Finset.prod_insert hpS', Finset.sum_insert hpS', Nat.cast_add, mul_add,
              Real.rpow_add hq0, ih]
  let M₁ : ℝ := (1 - q ^ (-δ))⁻¹
  have hqd_lt : q ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr hδ)
  have hqd_pos : 0 < q ^ (-δ) := Real.rpow_pos_of_pos hq0 _
  have hM₁_gt : 1 < M₁ := one_lt_inv₀ (sub_pos.mpr hqd_lt) |>.mpr (by linarith)
  let C₂ : ℝ := M₁ ^ AllSmall.card
  have hC₂ : 0 < C₂ := pow_pos (by linarith) _
  have h_sup_budget : ∀ (n : ℕ) (T : Polynomial F), T.Monic → T.natDegree ≤ n →
      (∑ k ∈ Finset.range (n + 1),
        (((Finset.univ : Finset (Fin k → F)).filter (fun x => smooth T (mkM k x))).card : ℝ)) ≤
        C₂ * q ^ ((2 * δ) * (n : ℝ)) := by
    intro n T hT hTn
    set P_T := (UniqueFactorizationMonoid.normalizedFactors T).toFinset
    let Kset := (Finset.range (n + 1)).sigma fun k =>
      (Finset.univ : Finset (Fin k → F)).filter (fun x => smooth T (mkM k x))
    have hK_card : (∑ k ∈ Finset.range (n + 1),
        (((Finset.univ : Finset (Fin k → F)).filter (fun x => smooth T (mkM k x))).card : ℝ)) =
        (Kset.card : ℝ) := by
      dsimp [Kset]
      rw [Finset.card_sigma, Nat.cast_sum]
    rw [hK_card]
    let polyOf : (Σ k : ℕ, Fin k → F) → Polynomial F := fun kx => mkM kx.1 kx.2
    have hpoly_inj : Set.InjOn polyOf (Kset : Set (Σ k : ℕ, Fin k → F)) := by
      rintro ⟨k₁, x₁⟩ _ ⟨k₂, x₂⟩ _ hab
      have hk : k₁ = k₂ := by
        have := congrArg Polynomial.natDegree hab
        simpa [polyOf, hmkM_natDeg] using this
      subst hk
      have hx : x₁ = x₂ := hmkM_inj k₁ hab
      subst hx
      rfl
    let expTuple : (Σ k : ℕ, Fin k → F) → (P_T → Fin (n + 1)) := fun kx p =>
      if hkx : kx ∈ Kset then
        ⟨(UniqueFactorizationMonoid.normalizedFactors (polyOf kx)).count p.1, by
          have hk_le : kx.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hkx).1)
          have hp_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p.1
            (Multiset.mem_toFinset.mp p.2)
          have hp_pos : 1 ≤ p.1.natDegree := h_irr_pos p.1 hp_irr
          have hnf_sum : (UniqueFactorizationMonoid.normalizedFactors (polyOf kx)).count p.1 *
              p.1.natDegree ≤ kx.1 := by
            have haK := UniqueFactorizationMonoid.prod_normalizedFactors
              (hmkM_monic kx.1 kx.2).ne_zero
            have hnz : (0 : Polynomial F) ∉ UniqueFactorizationMonoid.normalizedFactors (polyOf kx) :=
              UniqueFactorizationMonoid.zero_notMem_normalizedFactors _
            have hdegK : (UniqueFactorizationMonoid.normalizedFactors (polyOf kx)).prod.natDegree =
                kx.1 := by
              have h1 := h_deg_of_assoc _ _ (Multiset.prod_ne_zero hnz) haK
              exact h1.trans (hmkM_natDeg kx.1 kx.2)
            rw [← hdegK, natDegree_multiset_prod _ hnz, h_map_sum]
            by_cases hmem : p.1 ∈ (UniqueFactorizationMonoid.normalizedFactors (polyOf kx)).toFinset
            · exact Finset.single_le_sum (f := fun r : Polynomial F =>
                (UniqueFactorizationMonoid.normalizedFactors (polyOf kx)).count r * r.natDegree)
                (fun _ _ => Nat.zero_le _) hmem
            · rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hmem), zero_mul]
              exact Nat.zero_le _
          exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ hp_pos).trans (hnf_sum.trans hk_le))⟩
      else ⟨0, Nat.succ_pos _⟩
    have hexp_inj : Set.InjOn expTuple (Kset : Set (Σ k : ℕ, Fin k → F)) := by
      intro a ha b hb hab
      apply hpoly_inj ha hb
      have hsub : ∀ kx ∈ Kset, (UniqueFactorizationMonoid.normalizedFactors (polyOf kx)).toFinset ⊆ P_T := by
        intro kx hkx p hp
        have hsm : smooth T (polyOf kx) := (Finset.mem_filter.mp (Finset.mem_sigma.mp hkx).2).2
        have hpk : p ∣ polyOf kx := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
          (Multiset.mem_toFinset.mp hp)
        have hp_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
        have hp_pr := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
        have hpT : p ∣ T := hp_pr.dvd_of_dvd_pow (hpk.trans hsm)
        obtain ⟨r, hr, harr⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hT.ne_zero hp_irr hpT
        have hnorm_p : normalize p = p :=
          UniqueFactorizationMonoid.normalize_normalized_factor p (Multiset.mem_toFinset.mp hp)
        have hnorm_r : normalize r = r :=
          UniqueFactorizationMonoid.normalize_normalized_factor r hr
        have hpeq : p = r := by
          rw [← hnorm_p, ← hnorm_r]
          exact normalize_eq_normalize_iff.mpr harr.dvd_dvd
        rw [hpeq]
        exact Multiset.mem_toFinset.mpr hr
      have hnf_eq : UniqueFactorizationMonoid.normalizedFactors (polyOf a) =
          UniqueFactorizationMonoid.normalizedFactors (polyOf b) := by
        ext p
        by_cases hp : p ∈ P_T
        · have hval := congrArg Fin.val (congrFun hab ⟨p, hp⟩)
          simp only [expTuple, Finset.mem_coe.mp ha, Finset.mem_coe.mp hb, dite_true, Fin.val_mk] at hval
          exact hval
        · have h1 : p ∉ (UniqueFactorizationMonoid.normalizedFactors (polyOf a)).toFinset :=
            fun hm => hp (hsub a ha hm)
          have h2 : p ∉ (UniqueFactorizationMonoid.normalizedFactors (polyOf b)).toFinset :=
            fun hm => hp (hsub b hb hm)
          rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr h1),
            Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr h2)]
      have ha1 := UniqueFactorizationMonoid.prod_normalizedFactors (hmkM_monic a.1 a.2).ne_zero
      have ha2 := UniqueFactorizationMonoid.prod_normalizedFactors (hmkM_monic b.1 b.2).ne_zero
      rw [hnf_eq] at ha1
      exact h_monic_of_assoc _ _ (hmkM_monic a.1 a.2) (hmkM_monic b.1 b.2) (ha1.symm.trans ha2)
    have hK_weight : (Kset.card : ℝ) ≤ q ^ (δ * (n : ℝ)) *
        ∑ kx ∈ Kset, ∏ p : P_T, (q ^ (-δ * (p.1.natDegree : ℝ))) ^ (expTuple kx p : ℕ) := by
      rw [Finset.mul_sum]
      calc (Kset.card : ℝ) = ∑ _kx ∈ Kset, (1 : ℝ) := by simp
        _ ≤ ∑ kx ∈ Kset, q ^ (δ * (n : ℝ)) *
              ∏ p : P_T, (q ^ (-δ * (p.1.natDegree : ℝ))) ^ (expTuple kx p : ℕ) := by
            refine Finset.sum_le_sum fun kx hkx => ?_
            have hk_le : kx.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hkx).1)
            have hsub : (UniqueFactorizationMonoid.normalizedFactors (polyOf kx)).toFinset ⊆ P_T := by
              intro p hp
              have hsm : smooth T (polyOf kx) := (Finset.mem_filter.mp (Finset.mem_sigma.mp hkx).2).2
              have hpk : p ∣ polyOf kx := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
                (Multiset.mem_toFinset.mp hp)
              have hp_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
              have hp_pr := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
              have hpT : p ∣ T := hp_pr.dvd_of_dvd_pow (hpk.trans hsm)
              obtain ⟨r, hr, harr⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hT.ne_zero hp_irr hpT
              have hnorm_p : normalize p = p :=
                UniqueFactorizationMonoid.normalize_normalized_factor p (Multiset.mem_toFinset.mp hp)
              have hnorm_r : normalize r = r :=
                UniqueFactorizationMonoid.normalize_normalized_factor r hr
              have hpeq : p = r := by
                rw [← hnorm_p, ← hnorm_r]
                exact normalize_eq_normalize_iff.mpr harr.dvd_dvd
              rw [hpeq]
              exact Multiset.mem_toFinset.mpr hr
            have hprod_eq : (∏ p : P_T, (q ^ (-δ * (p.1.natDegree : ℝ))) ^ (expTuple kx p : ℕ)) =
                q ^ (-δ * (kx.1 : ℝ)) := by
              have hdeg_sum : ∑ p : P_T, (expTuple kx p : ℕ) * p.1.natDegree = kx.1 := by
                have haK := UniqueFactorizationMonoid.prod_normalizedFactors
                  (hmkM_monic kx.1 kx.2).ne_zero
                have hnz : (0 : Polynomial F) ∉ UniqueFactorizationMonoid.normalizedFactors (polyOf kx) :=
                  UniqueFactorizationMonoid.zero_notMem_normalizedFactors _
                have hdegK : (UniqueFactorizationMonoid.normalizedFactors (polyOf kx)).prod.natDegree =
                    kx.1 := by
                  have h1 := h_deg_of_assoc _ _ (Multiset.prod_ne_zero hnz) haK
                  exact h1.trans (hmkM_natDeg kx.1 kx.2)
                have hlhs : ∑ p : P_T, (expTuple kx p : ℕ) * p.1.natDegree =
                    ∑ p ∈ P_T, (UniqueFactorizationMonoid.normalizedFactors (polyOf kx)).count p * p.natDegree := by
                  rw [← Finset.sum_coe_sort P_T (fun p =>
                    (UniqueFactorizationMonoid.normalizedFactors (polyOf kx)).count p * p.natDegree)]
                  refine Finset.sum_congr rfl fun p _ => ?_
                  simp only [expTuple, hkx, dite_true, Fin.val_mk]
                rw [hlhs, ← hdegK, natDegree_multiset_prod _ hnz, h_map_sum]
                exact (Finset.sum_subset hsub fun r _ hrn => by
                  rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hrn), zero_mul]).symm
              rw [← hdeg_sum]
              clear hk_le hsub
              have hpow_rw : ∀ p : P_T,
                  (q ^ (-δ * (p.1.natDegree : ℝ))) ^ (expTuple kx p : ℕ) =
                    q ^ (-δ * (((expTuple kx p : ℕ) * p.1.natDegree : ℕ) : ℝ)) := fun p => by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
                push_cast
                ring_nf
              simp_rw [hpow_rw]
              have hprod_rpow : ∀ (s : Finset P_T) (g : P_T → ℕ),
                  ∏ p ∈ s, q ^ (-δ * (g p : ℝ)) = q ^ (-δ * ((∑ p ∈ s, g p : ℕ) : ℝ)) := by
                intro s g
                induction s using Finset.induction_on with
                | empty => simp
                | @insert p s' hps' ih =>
                  rw [Finset.prod_insert hps', Finset.sum_insert hps', Nat.cast_add, mul_add,
                    Real.rpow_add hq0, ih]
              exact hprod_rpow Finset.univ (fun p => (expTuple kx p : ℕ) * p.1.natDegree)
            rw [hprod_eq, ← Real.rpow_add hq0]
            refine Real.one_le_rpow hq1.le ?_
            have hk_r : (kx.1 : ℝ) ≤ n := by exact_mod_cast hk_le
            have hnonneg : 0 ≤ δ * ((n : ℝ) - (kx.1 : ℝ)) := mul_nonneg hδ.le (sub_nonneg.mpr hk_r)
            linarith
    have hsum_img : ∑ kx ∈ Kset, ∏ p : P_T, (q ^ (-δ * (p.1.natDegree : ℝ))) ^ (expTuple kx p : ℕ) ≤
        ∑ e : P_T → Fin (n + 1), ∏ p : P_T, (q ^ (-δ * (p.1.natDegree : ℝ))) ^ (e p : ℕ) := by
      have himg := Finset.sum_image (f := fun e : P_T → Fin (n + 1) =>
        ∏ p : P_T, (q ^ (-δ * (p.1.natDegree : ℝ))) ^ (e p : ℕ))
        (g := expTuple) (s := Kset) (fun a ha b hb hab => hexp_inj ha hb hab)
      rw [← himg]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
    have hgeom_prod : (∑ e : P_T → Fin (n + 1),
          ∏ p : P_T, (q ^ (-δ * (p.1.natDegree : ℝ))) ^ (e p : ℕ)) =
        ∏ p : P_T, ∑ j : Fin (n + 1), (q ^ (-δ * (p.1.natDegree : ℝ))) ^ (j : ℕ) := by
      exact (Fintype.prod_sum (fun (p : P_T) (j : Fin (n + 1)) =>
        (q ^ (-δ * (p.1.natDegree : ℝ))) ^ (j : ℕ))).symm
    have hgeom_le : (∏ p : P_T, ∑ j : Fin (n + 1), (q ^ (-δ * (p.1.natDegree : ℝ))) ^ (j : ℕ)) ≤
        ∏ p ∈ P_T, (1 - q ^ (-δ * (p.natDegree : ℝ)))⁻¹ := by
      rw [← Finset.prod_coe_sort P_T (fun p => (1 - q ^ (-δ * (p.natDegree : ℝ)))⁻¹)]
      refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun p _ => ?_
      have hp_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p.1 (Multiset.mem_toFinset.mp p.2)
      have hp_pos : 1 ≤ p.1.natDegree := h_irr_pos p.1 hp_irr
      let u : ℝ := q ^ (-δ * (p.1.natDegree : ℝ))
      have hu_nn : 0 ≤ u := by positivity
      have hu_lt : u < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1
        (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hδ) (by exact_mod_cast hp_pos))
      have hsum_fin : ∑ j : Fin (n + 1), u ^ (j : ℕ) = ∑ j ∈ Finset.range (n + 1), u ^ j :=
        Fin.sum_univ_eq_sum_range (fun j => u ^ j) (n + 1)
      rw [hsum_fin, geom_sum_eq hu_lt.ne]
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
      refine div_le_of_le_mul₀ (sub_pos.mpr hu_lt).le (by positivity) ?_
      rw [inv_mul_cancel₀ (sub_ne_zero.mpr hu_lt.ne')]
      linarith [pow_nonneg hu_nn (n + 1)]
    let P_small := P_T.filter (fun p => p.natDegree < D₀)
    let P_large := P_T.filter (fun p => ¬ p.natDegree < D₀)
    have hP_split : ∏ p ∈ P_T, (1 - q ^ (-δ * (p.natDegree : ℝ)))⁻¹ =
        (∏ p ∈ P_small, (1 - q ^ (-δ * (p.natDegree : ℝ)))⁻¹) *
          ∏ p ∈ P_large, (1 - q ^ (-δ * (p.natDegree : ℝ)))⁻¹ :=
      (Finset.prod_filter_mul_prod_filter_not P_T (fun p => p.natDegree < D₀) _).symm
    have hP_small_sub : P_small ⊆ AllSmall := by
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      have hp_deg := (Finset.mem_filter.mp hp).2
      have hp_mon := h_mem_nf_monic T p (Multiset.mem_toFinset.mp hpP)
      exact Finset.mem_biUnion.mpr ⟨p.natDegree, Finset.mem_range.mpr hp_deg,
        Finset.mem_image.mpr ⟨fun i => p.coeff (i : ℕ), Finset.mem_univ _,
          (h_eq_mkM p hp_mon).symm⟩⟩
    have hP_small_bd : ∏ p ∈ P_small, (1 - q ^ (-δ * (p.natDegree : ℝ)))⁻¹ ≤ C₂ := by
      calc ∏ p ∈ P_small, (1 - q ^ (-δ * (p.natDegree : ℝ)))⁻¹
          ≤ ∏ _p ∈ P_small, M₁ := by
            refine Finset.prod_le_prod₀ (fun p hp => by
              have hp_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p
                (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
              have hp_pos : 1 ≤ p.natDegree := h_irr_pos p hp_irr
              have hu_lt : q ^ (-δ * (p.natDegree : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1
                (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hδ) (by exact_mod_cast hp_pos))
              exact inv_nonneg.mpr (sub_pos.mpr hu_lt).le) fun p hp => ?_
            have hp_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p
              (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
            have hp_pos : 1 ≤ p.natDegree := h_irr_pos p hp_irr
            have hle : q ^ (-δ * (p.natDegree : ℝ)) ≤ q ^ (-δ) := by
              refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
              have hp_r : (1 : ℝ) ≤ p.natDegree := by exact_mod_cast hp_pos
              nlinarith
            have hpos1 : 0 < 1 - q ^ (-δ * (p.natDegree : ℝ)) := by linarith
            exact inv_anti₀ (sub_pos.mpr hqd_lt) (by linarith)
        _ = M₁ ^ P_small.card := Finset.prod_const _
        _ ≤ C₂ := pow_le_pow_right₀ hM₁_gt.le (Finset.card_le_card hP_small_sub)
    have hP_large_bd : ∏ p ∈ P_large, (1 - q ^ (-δ * (p.natDegree : ℝ)))⁻¹ ≤
        q ^ (δ * (n : ℝ)) := by
      have hterm_le : ∏ p ∈ P_large, (1 - q ^ (-δ * (p.natDegree : ℝ)))⁻¹ ≤
          ∏ p ∈ P_large, q ^ (δ * (p.natDegree : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun p hp => by
          have hp_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p
            (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
          have hp_pos : 1 ≤ p.natDegree := h_irr_pos p hp_irr
          have hu_lt : q ^ (-δ * (p.natDegree : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1
            (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hδ) (by exact_mod_cast hp_pos))
          exact inv_nonneg.mpr (sub_pos.mpr hu_lt).le) fun p hp => ?_
        have hp_ge : D₀ ≤ p.natDegree := le_of_not_gt (Finset.mem_filter.mp hp).2
        have h2le : (2 : ℝ) ≤ q ^ (δ * (p.natDegree : ℝ)) :=
          (hD₀ D₀ le_rfl).trans (Real.rpow_le_rpow_of_exponent_le hq1.le
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp_ge) hδ.le))
        have hinv : q ^ (-δ * (p.natDegree : ℝ)) = (q ^ (δ * (p.natDegree : ℝ)))⁻¹ := by
          rw [neg_mul, Real.rpow_neg hq0.le]
        rw [hinv]
        have hpos : 0 < 1 - (q ^ (δ * (p.natDegree : ℝ)))⁻¹ := by
          have : (q ^ (δ * (p.natDegree : ℝ)))⁻¹ ≤ 1 / 2 := by
            rw [inv_le_iff_one_le_mul₀ (by positivity)]
            linarith
          linarith
        rw [inv_le_iff_one_le_mul₀ hpos]
        have hmul1 : q ^ (δ * (p.natDegree : ℝ)) * (1 - (q ^ (δ * (p.natDegree : ℝ)))⁻¹) =
            q ^ (δ * (p.natDegree : ℝ)) - 1 := by
          rw [mul_sub, mul_one, mul_inv_cancel₀ (by positivity)]
        linarith
      have hdeg_le : ∑ p ∈ P_large, p.natDegree ≤ n := by
        have hsub_T : P_large ⊆ P_T := Finset.filter_subset _ _
        have h1 : ∑ p ∈ P_large, p.natDegree ≤ ∑ p ∈ P_T, p.natDegree :=
          Finset.sum_le_sum_of_subset hsub_T
        have h2 : ∑ p ∈ P_T, p.natDegree ≤ T.natDegree := by
          have haT := UniqueFactorizationMonoid.prod_normalizedFactors hT.ne_zero
          have hnz : (0 : Polynomial F) ∉ UniqueFactorizationMonoid.normalizedFactors T :=
            UniqueFactorizationMonoid.zero_notMem_normalizedFactors T
          have hdegT : (UniqueFactorizationMonoid.normalizedFactors T).prod.natDegree = T.natDegree :=
            h_deg_of_assoc _ _ (Multiset.prod_ne_zero hnz) haT
          rw [← hdegT, natDegree_multiset_prod _ hnz, h_map_sum]
          refine Finset.sum_le_sum fun r hr => ?_
          have hcnt : 1 ≤ (UniqueFactorizationMonoid.normalizedFactors T).count r :=
            Nat.succ_le_of_lt (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr))
          exact Nat.le_mul_of_pos_left r.natDegree hcnt
        exact (h1.trans h2).trans hTn
      have hprod_q : (∏ p ∈ P_large, q ^ (δ * (p.natDegree : ℝ))) =
          q ^ (δ * ((∑ p ∈ P_large, p.natDegree : ℕ) : ℝ)) := by
        clear hterm_le hdeg_le
        induction P_large using Finset.induction_on with
        | empty => simp
        | @insert p s hps ih =>
          rw [Finset.prod_insert hps, Finset.sum_insert hps, Nat.cast_add, mul_add,
            Real.rpow_add hq0, ih]
      exact hterm_le.trans (hprod_q.le.trans (Real.rpow_le_rpow_of_exponent_le hq1.le
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdeg_le) hδ.le)))
    have hP_large_nn : 0 ≤ ∏ p ∈ P_large, (1 - q ^ (-δ * (p.natDegree : ℝ)))⁻¹ := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p
        (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
      have hp_pos : 1 ≤ p.natDegree := h_irr_pos p hp_irr
      have hu_lt : q ^ (-δ * (p.natDegree : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1
        (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hδ) (by exact_mod_cast hp_pos))
      exact inv_nonneg.mpr (sub_pos.mpr hu_lt).le
    calc (Kset.card : ℝ)
        ≤ q ^ (δ * (n : ℝ)) *
            ∑ kx ∈ Kset, ∏ p : P_T, (q ^ (-δ * (p.1.natDegree : ℝ))) ^ (expTuple kx p : ℕ) := hK_weight
      _ ≤ q ^ (δ * (n : ℝ)) *
            ∑ e : P_T → Fin (n + 1), ∏ p : P_T, (q ^ (-δ * (p.1.natDegree : ℝ))) ^ (e p : ℕ) :=
          mul_le_mul_of_nonneg_left hsum_img (Real.rpow_pos_of_pos hq0 _).le
      _ ≤ q ^ (δ * (n : ℝ)) * (∏ p ∈ P_T, (1 - q ^ (-δ * (p.natDegree : ℝ)))⁻¹) :=
          mul_le_mul_of_nonneg_left (hgeom_prod.trans_le hgeom_le) (Real.rpow_pos_of_pos hq0 _).le
      _ = q ^ (δ * (n : ℝ)) * ((∏ p ∈ P_small, (1 - q ^ (-δ * (p.natDegree : ℝ)))⁻¹) *
            ∏ p ∈ P_large, (1 - q ^ (-δ * (p.natDegree : ℝ)))⁻¹) := by rw [hP_split]
      _ ≤ q ^ (δ * (n : ℝ)) * (C₂ * q ^ (δ * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hP_small_bd hP_large_bd
            hP_large_nn hC₂.le) (Real.rpow_pos_of_pos hq0 _).le
      _ = C₂ * (q ^ (δ * (n : ℝ)) * q ^ (δ * (n : ℝ))) := by ring
      _ = C₂ * q ^ ((2 * δ) * (n : ℝ)) := by
          rw [← Real.rpow_add hq0]
          congr 2
          ring
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun n b T h hT hTn hh hbn => ?_⟩
  have hinner : ∀ k ∈ Finset.Icc b n,
      ∀ x ∈ (Finset.univ : Finset (Fin k → F)).filter (fun x => smooth T (mkM k x)),
      (∑ y : Fin (n - k) → F,
        let Z := T * mkM k x * mkM (n - k) y - h
        if Z = 0 then (0 : ℝ) else ((divs Z).card : ℝ)) ≤
        C₁ * q ^ (((n - b : ℕ) : ℝ) + (2 * δ) * (n : ℝ)) := by
    intro k hk _x _hx
    have hbk : b ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hterm : ∀ y : Fin (n - k) → F,
        (let Z := T * mkM k _x * mkM (n - k) y - h
         if Z = 0 then (0 : ℝ) else ((divs Z).card : ℝ)) ≤
          C₁ * q ^ ((2 * δ) * (n : ℝ)) := by
      intro y
      dsimp only
      split_ifs with hZ0
      · exact mul_nonneg hC₁.le (Real.rpow_pos_of_pos hq0 _).le
      · have hdegP : (T * mkM k _x * mkM (n - k) y).natDegree ≤ 2 * n := by
          calc (T * mkM k _x * mkM (n - k) y).natDegree
              ≤ (T * mkM k _x).natDegree + (mkM (n - k) y).natDegree := natDegree_mul_le
            _ ≤ (T.natDegree + (mkM k _x).natDegree) + (mkM (n - k) y).natDegree :=
                Nat.add_le_add_right natDegree_mul_le _
            _ = T.natDegree + k + (n - k) := by rw [hmkM_natDeg, hmkM_natDeg]
            _ ≤ n + k + (n - k) := by omega
            _ = 2 * n := by omega
        have hdegZ : (T * mkM k _x * mkM (n - k) y - h).natDegree ≤ 2 * n :=
          (natDegree_sub_le _ _).trans (max_le hdegP hh)
        refine (h_div_budget _ hZ0).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hq1.le ?_) hC₁.le)
        have hdegZ_r : ((T * mkM k _x * mkM (n - k) y - h).natDegree : ℝ) ≤ 2 * (n : ℝ) := by
          exact_mod_cast hdegZ
        linarith [mul_le_mul_of_nonneg_left hdegZ_r hδ.le]
    calc (∑ y : Fin (n - k) → F,
          let Z := T * mkM k _x * mkM (n - k) y - h
          if Z = 0 then (0 : ℝ) else ((divs Z).card : ℝ))
        ≤ ∑ _y : Fin (n - k) → F, C₁ * q ^ ((2 * δ) * (n : ℝ)) :=
          Finset.sum_le_sum fun y _ => hterm y
      _ = q ^ ((n - k : ℕ) : ℝ) * (C₁ * q ^ ((2 * δ) * (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Real.rpow_natCast]
      _ ≤ q ^ ((n - b : ℕ) : ℝ) * (C₁ * q ^ ((2 * δ) * (n : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hq1.le (Nat.cast_le.mpr (Nat.sub_le_sub_left hbk n))
      _ = C₁ * q ^ (((n - b : ℕ) : ℝ) + (2 * δ) * (n : ℝ)) := by
          rw [Real.rpow_add hq0]
          ring
  calc (∑ k ∈ Finset.Icc b n,
        ∑ x ∈ (Finset.univ : Finset (Fin k → F)).filter (fun x => smooth T (mkM _ x)),
        ∑ y : Fin (n - k) → F,
          let Z := T * mkM _ x * mkM _ y - h
          if Z = 0 then (0 : ℝ) else ((divs Z).card : ℝ))
      ≤ ∑ k ∈ Finset.Icc b n,
          ∑ _x ∈ (Finset.univ : Finset (Fin k → F)).filter (fun x => smooth T (mkM k x)),
            C₁ * q ^ (((n - b : ℕ) : ℝ) + (2 * δ) * (n : ℝ)) :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun x hx => hinner k hk x hx
    _ = (∑ k ∈ Finset.Icc b n,
          (((Finset.univ : Finset (Fin k → F)).filter (fun x => smooth T (mkM k x))).card : ℝ)) *
          (C₁ * q ^ (((n - b : ℕ) : ℝ) + (2 * δ) * (n : ℝ))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∑ k ∈ Finset.range (n + 1),
          (((Finset.univ : Finset (Fin k → F)).filter (fun x => smooth T (mkM k x))).card : ℝ)) *
          (C₁ * q ^ (((n - b : ℕ) : ℝ) + (2 * δ) * (n : ℝ))) := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
          (fun _ _ _ => Nat.cast_nonneg _)) (mul_nonneg hC₁.le (Real.rpow_pos_of_pos hq0 _).le)
    _ ≤ (C₂ * q ^ ((2 * δ) * (n : ℝ))) * (C₁ * q ^ (((n - b : ℕ) : ℝ) + (2 * δ) * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right (h_sup_budget n T hT hTn) (mul_nonneg hC₁.le (Real.rpow_pos_of_pos hq0 _).le)
    _ = (C₁ * C₂) * q ^ (((n - b : ℕ) : ℝ) + ε * (n : ℝ)) := by
        have hsum_exp : (2 * δ) * (n : ℝ) + (((n - b : ℕ) : ℝ) + (2 * δ) * (n : ℝ)) =
            ((n - b : ℕ) : ℝ) + ε * (n : ℝ) := by
          dsimp [δ]
          ring
        calc (C₂ * q ^ ((2 * δ) * (n : ℝ))) * (C₁ * q ^ (((n - b : ℕ) : ℝ) + (2 * δ) * (n : ℝ)))
            = (C₁ * C₂) * (q ^ ((2 * δ) * (n : ℝ)) * q ^ (((n - b : ℕ) : ℝ) + (2 * δ) * (n : ℝ))) := by ring
          _ = (C₁ * C₂) * q ^ ((2 * δ) * (n : ℝ) + (((n - b : ℕ) : ℝ) + (2 * δ) * (n : ℝ))) := by
              rw [← Real.rpow_add hq0]
          _ = (C₁ * C₂) * q ^ (((n - b : ℕ) : ℝ) + ε * (n : ℝ)) := by rw [hsum_exp]
