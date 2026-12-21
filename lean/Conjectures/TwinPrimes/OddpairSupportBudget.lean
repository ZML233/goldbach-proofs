import Mathlib

theorem Conjectures.TwinPrimes.OddpairSupportBudget : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let smooth := fun (T K : Polynomial F) => K ∣ T^K.natDegree
      let count := fun (n : ℕ) (T : Polynomial F) =>
        ∑ k ∈ Finset.range (n+1),
          ((Finset.univ : Finset (Fin k → F)).filter (fun x => smooth T (mkM _ x))).card
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ) (T : Polynomial F), T.Monic → T.natDegree ≤ n →
          (count n T : ℝ) ≤ C * q^(ε * (n : ℝ))) := by
  classical
  intro F _ _ _ q mkV mkM smooth count ε hε
  have hcard_gt1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hq_gt1 : (1 : ℝ) < q := by
    change (1 : ℝ) < (Fintype.card F : ℝ)
    exact_mod_cast hcard_gt1
  have hq_pos : (0 : ℝ) < q := by linarith
  let ε₀ : ℝ := ε / 2
  have hε₀ : 0 < ε₀ := half_pos hε
  have hqε₀_gt1 : (1 : ℝ) < q ^ ε₀ := Real.one_lt_rpow hq_gt1 hε₀
  obtain ⟨D₀_raw, hD₀_raw⟩ := pow_unbounded_of_one_lt (2 : ℝ) hqε₀_gt1
  let D₀ : ℕ := max 1 D₀_raw
  have hD₀_ge1 : 1 ≤ D₀ := le_max_left 1 D₀_raw
  have hqD₀_ge2 : (2 : ℝ) ≤ q ^ (ε₀ * (D₀ : ℝ)) := by
    have hpow : (q ^ ε₀) ^ D₀_raw ≤ (q ^ ε₀) ^ D₀ :=
      pow_le_pow_right₀ hqε₀_gt1.le (le_max_right 1 D₀_raw)
    have hrw : (q ^ ε₀) ^ D₀ = q ^ (ε₀ * (D₀ : ℝ)) := by
      rw [← Real.rpow_natCast (q ^ ε₀) D₀, ← Real.rpow_mul hq_pos.le]
    linarith [hD₀_raw.le]
  let baseR : ℝ := q ^ (-ε₀)
  have hbaseR_pos : 0 < baseR := Real.rpow_pos_of_pos hq_pos (-ε₀)
  have hbaseR_lt1 : baseR < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq_gt1 (neg_lt_zero.mpr hε₀)
  have h1m_pos : 0 < 1 - baseR := sub_pos.mpr hbaseR_lt1
  let smallFactor : ℝ := (1 - baseR)⁻¹
  have hsf_ge1 : 1 ≤ smallFactor :=
    one_le_inv₀ h1m_pos |>.mpr (sub_le_self 1 hbaseR_pos.le)
  let N_small : ℕ := ∑ k ∈ Finset.range D₀, (Fintype.card F) ^ k
  let C : ℝ := smallFactor ^ N_small
  have hC_pos : 0 < C := pow_pos (by linarith) N_small
  refine ⟨C, hC_pos, fun n T hTm hTdeg => ?_⟩
  have hT_ne : T ≠ 0 := hTm.ne_zero
  have hcoeff_mkV : ∀ (k : ℕ) (x : Fin k → F) (j : ℕ),
      (mkV k x).coeff j = if h : j < k then x ⟨j, h⟩ else 0 := by
    intro k x j
    dsimp only [mkV]
    rw [Polynomial.finsetSum_coeff]
    split_ifs with hj
    · rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro b _ hb
        have hne : j ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with heq
        · exact absurd heq hne
        · rfl
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · apply Finset.sum_eq_zero
      intro b _
      have hne : j ≠ (b : ℕ) := fun h => hj (h ▸ b.isLt)
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with heq
      · exact absurd heq hne
      · rfl
  have hmkM_deg : ∀ (k : ℕ) (x : Fin k → F), (mkM k x).natDegree = k := by
    intro k x
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      dsimp only [mkM]
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, hcoeff_mkV]
      have h1 : j ≠ k := ne_of_gt hj
      have h2 : ¬ j < k := not_lt_of_ge hj.le
      simp [h1, h2]
    · dsimp only [mkM]
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, hcoeff_mkV]
      simp
  have hmkM_monic : ∀ (k : ℕ) (x : Fin k → F), (mkM k x).Monic := by
    intro k x
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hmkM_deg]
    dsimp only [mkM]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, hcoeff_mkV]
    simp
  have hmkM_inj : ∀ k : ℕ, Function.Injective (mkM k) := by
    intro k x y hxy
    ext ⟨i, hi⟩
    have hc := congrArg (fun p : Polynomial F => p.coeff i) hxy
    dsimp only [mkM] at hc
    have hik : i ≠ k := hi.ne
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, hcoeff_mkV] at hc
    simp only [hik, ↓reduceIte, zero_add, hi, ↓reduceDIte] at hc
    exact hc
  have hmonic_of_norm : ∀ P : Polynomial F, P ≠ 0 → normalize P = P → P.Monic := by
    intro P hP hnorm
    have hm := Polynomial.monic_normalize hP
    rwa [hnorm] at hm
  have hmonic_mprod : ∀ s : Multiset (Polynomial F), (∀ P ∈ s, P.Monic) → s.prod.Monic := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => exact Polynomial.monic_one
    | @cons a s ih =>
      rw [Multiset.prod_cons]
      exact (hs a (Multiset.mem_cons_self _ _)).mul
        (ih fun P hP => hs P (Multiset.mem_cons_of_mem hP))
  have hprod_nf : ∀ K : Polynomial F, K.Monic →
      (UniqueFactorizationMonoid.normalizedFactors K).prod = K := by
    intro K hKm
    have hK_ne : K ≠ 0 := hKm.ne_zero
    have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hK_ne
    have hprod_monic : (UniqueFactorizationMonoid.normalizedFactors K).prod.Monic := by
      apply hmonic_mprod
      intro P hP
      exact hmonic_of_norm P
        (UniqueFactorizationMonoid.prime_of_normalized_factor P hP).ne_zero
        (UniqueFactorizationMonoid.normalize_normalized_factor P hP)
    exact Polynomial.eq_of_monic_of_associated hprod_monic hKm hassoc
  let P_T : Finset (Polynomial F) := (UniqueFactorizationMonoid.normalizedFactors T).toFinset
  have hPT_spec : ∀ P ∈ P_T, P.Monic ∧ Irreducible P ∧ P ∣ T := by
    intro P hP
    have hP_nf : P ∈ UniqueFactorizationMonoid.normalizedFactors T :=
      Multiset.mem_toFinset.mp hP
    have hP_pr := UniqueFactorizationMonoid.prime_of_normalized_factor P hP_nf
    have hP_mon := hmonic_of_norm P hP_pr.ne_zero
      (UniqueFactorizationMonoid.normalize_normalized_factor P hP_nf)
    exact ⟨hP_mon, hP_pr.irreducible, UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP_nf⟩
  have hPT_deg_ge1 : ∀ P ∈ P_T, 1 ≤ P.natDegree := by
    intro P hP
    obtain ⟨hPm, hPi, _⟩ := hPT_spec P hP
    by_contra h0
    have hdeg0 : P.natDegree = 0 := by omega
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPm hdeg0
    rw [hP1] at hPi
    exact not_irreducible_one hPi
  have hPT_prod_dvd : ∏ P ∈ P_T, P ∣ T := by
    have hle : P_T.val ≤ UniqueFactorizationMonoid.normalizedFactors T :=
      Multiset.dedup_le _
    obtain ⟨Q, hQ⟩ := Multiset.le_iff_exists_add.mp hle
    have hprod_eq : (UniqueFactorizationMonoid.normalizedFactors T).prod =
        (∏ P ∈ P_T, P) * Q.prod := by
      rw [hQ, Multiset.prod_add, Finset.prod_eq_multiset_prod]
      simp
    rw [hprod_nf T hTm] at hprod_eq
    exact ⟨Q.prod, hprod_eq⟩
  have hPT_sum_deg : ∑ P ∈ P_T, P.natDegree ≤ T.natDegree := by
    have hdeg_prod : (∏ P ∈ P_T, P).natDegree = ∑ P ∈ P_T, P.natDegree :=
      Polynomial.natDegree_prod_of_monic P_T id fun P hP => (hPT_spec P hP).1
    rw [← hdeg_prod]
    exact Polynomial.natDegree_le_of_dvd hPT_prod_dvd hT_ne
  have hmultiset_prod : ∀ s : Multiset (Polynomial F),
      ∀ A : Finset (Polynomial F), s.toFinset ⊆ A →
      s.prod = ∏ P ∈ A, P ^ (s.count P) := by
    intro s A hsA
    have h1 : ∀ t : Multiset (Polynomial F),
        t.prod = ∏ P ∈ t.toFinset, P ^ (t.count P) := by
      intro t
      induction t using Multiset.induction_on with
      | empty => simp
      | @cons a t ih =>
        by_cases ha : a ∈ t
        · have hto : (a ::ₘ t).toFinset = t.toFinset := by
            ext x
            simp only [Multiset.mem_toFinset, Multiset.mem_cons]
            exact ⟨fun h => h.elim (fun he => he ▸ ha) id, Or.inr⟩
          rw [hto, Multiset.prod_cons, ih]
          rw [← Finset.mul_prod_erase t.toFinset _ (Multiset.mem_toFinset.mpr ha)]
          rw [← Finset.mul_prod_erase t.toFinset _ (Multiset.mem_toFinset.mpr ha)]
          have hrest : ∏ x ∈ t.toFinset.erase a, x ^ (a ::ₘ t).count x =
              ∏ x ∈ t.toFinset.erase a, x ^ t.count x := by
            refine Finset.prod_congr rfl fun x hx => ?_
            have hne : x ≠ a := (Finset.mem_erase.mp hx).1
            rw [Multiset.count_cons_of_ne hne]
          rw [hrest, Multiset.count_cons_self, pow_succ']
          ring
        · have hto : (a ::ₘ t).toFinset = insert a t.toFinset := by
            ext x
            simp only [Multiset.mem_toFinset, Multiset.mem_cons, Finset.mem_insert]
          have hnot : a ∉ t.toFinset := fun h => ha (Multiset.mem_toFinset.mp h)
          rw [hto, Finset.prod_insert hnot, Multiset.prod_cons, ih]
          have hrest : ∏ x ∈ t.toFinset, x ^ (a ::ₘ t).count x =
              ∏ x ∈ t.toFinset, x ^ t.count x := by
            refine Finset.prod_congr rfl fun x hx => ?_
            have hne : x ≠ a := fun h => hnot (h ▸ hx)
            rw [Multiset.count_cons_of_ne hne]
          rw [hrest, Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha, pow_one]
    rw [h1 s]
    exact Finset.prod_subset (f := fun P => P ^ (s.count P)) hsA fun P _ hP => by
      rw [Multiset.count_eq_zero.mpr (fun h => hP (Multiset.mem_toFinset.mpr h)), pow_zero]
  have hK_factor : ∀ K : Polynomial F, K.Monic → smooth T K →
      (UniqueFactorizationMonoid.normalizedFactors K).toFinset ⊆ P_T := by
    intro K hKm hsm P hP
    have hP_nf : P ∈ UniqueFactorizationMonoid.normalizedFactors K :=
      Multiset.mem_toFinset.mp hP
    have hP_pr := UniqueFactorizationMonoid.prime_of_normalized_factor P hP_nf
    have hP_norm := UniqueFactorizationMonoid.normalize_normalized_factor P hP_nf
    have hP_dvd_K := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP_nf
    have hP_dvd_Tpow : P ∣ T ^ K.natDegree := hP_dvd_K.trans hsm
    have hP_dvd_T : P ∣ T := hP_pr.dvd_of_dvd_pow hP_dvd_Tpow
    have hle : UniqueFactorizationMonoid.normalizedFactors P ≤
        UniqueFactorizationMonoid.normalizedFactors T :=
      (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        hP_pr.ne_zero hT_ne).mp hP_dvd_T
    rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hP_pr.irreducible, hP_norm] at hle
    exact Multiset.mem_toFinset.mpr (Multiset.singleton_le.mp hle)
  have hK_repr : ∀ K : Polynomial F, K.Monic → smooth T K →
      K = ∏ P ∈ P_T, P ^ ((UniqueFactorizationMonoid.normalizedFactors K).count P) := by
    intro K hKm hsm
    calc
      K = (UniqueFactorizationMonoid.normalizedFactors K).prod := (hprod_nf K hKm).symm
      _ = ∏ P ∈ P_T, P ^ ((UniqueFactorizationMonoid.normalizedFactors K).count P) :=
          hmultiset_prod _ P_T (hK_factor K hKm hsm)
  have hK_deg : ∀ K : Polynomial F, K.Monic → smooth T K →
      K.natDegree = ∑ P ∈ P_T, (UniqueFactorizationMonoid.normalizedFactors K).count P * P.natDegree := by
    intro K hKm hsm
    have hK_eq := hK_repr K hKm hsm
    conv_lhs => rw [hK_eq]
    rw [Polynomial.natDegree_prod_of_monic P_T
      (fun P => P ^ ((UniqueFactorizationMonoid.normalizedFactors K).count P))
      (fun P hP => ((hPT_spec P hP).1).pow _)]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [Polynomial.natDegree_pow]
  let S : Finset (Σ k : ℕ, Fin k → F) :=
    (Finset.range (n + 1)).sigma fun k =>
      (Finset.univ : Finset (Fin k → F)).filter fun x => smooth T (mkM k x)
  have hcount_eq : count n T = S.card := by
    dsimp only [count, S]
    rw [Finset.card_sigma]
  let eMap : (Σ k : ℕ, Fin k → F) → (P_T → ℕ) := fun p P =>
    (UniqueFactorizationMonoid.normalizedFactors (mkM p.1 p.2)).count P.1
  have heMap_inj : Set.InjOn eMap (S : Set (Σ k : ℕ, Fin k → F)) := by
    intro ⟨k1, x1⟩ h1 ⟨k2, x2⟩ h2 heq
    have h1' := Finset.mem_sigma.mp h1
    have h2' := Finset.mem_sigma.mp h2
    have hsm1 : smooth T (mkM k1 x1) := (Finset.mem_filter.mp h1'.2).2
    have hsm2 : smooth T (mkM k2 x2) := (Finset.mem_filter.mp h2'.2).2
    have hK1 := hK_repr (mkM k1 x1) (hmkM_monic k1 x1) hsm1
    have hK2 := hK_repr (mkM k2 x2) (hmkM_monic k2 x2) hsm2
    have hprod_eq :
        ∏ P ∈ P_T, P ^ ((UniqueFactorizationMonoid.normalizedFactors (mkM k1 x1)).count P) =
        ∏ P ∈ P_T, P ^ ((UniqueFactorizationMonoid.normalizedFactors (mkM k2 x2)).count P) := by
      rw [← Finset.prod_attach P_T, ← Finset.prod_attach P_T]
      refine Finset.prod_congr rfl fun P _ => ?_
      have hv := congrFun heq P
      dsimp only [eMap] at hv
      rw [hv]
    have hmk_eq : mkM k1 x1 = mkM k2 x2 := by rw [hK1, hK2, hprod_eq]
    have hdeg_eq : k1 = k2 := by
      have := congrArg Polynomial.natDegree hmk_eq
      rwa [hmkM_deg, hmkM_deg] at this
    subst hdeg_eq
    congr 1
    exact hmkM_inj k1 hmk_eq
  have heMap_le : ∀ p ∈ S, ∀ P : P_T, eMap p P ≤ n := by
    intro ⟨k, x⟩ hp P
    have hp' := Finset.mem_sigma.mp hp
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.1)
    have hsm : smooth T (mkM k x) := (Finset.mem_filter.mp hp'.2).2
    have hdeg := hK_deg (mkM k x) (hmkM_monic k x) hsm
    rw [hmkM_deg] at hdeg
    have hle_sum :
        (UniqueFactorizationMonoid.normalizedFactors (mkM k x)).count P.1 * P.1.natDegree ≤ k := by
      conv_rhs => rw [hdeg]
      exact Finset.single_le_sum
        (f := fun Q => (UniqueFactorizationMonoid.normalizedFactors (mkM k x)).count Q * Q.natDegree)
        (fun Q _ => Nat.zero_le _) P.2
    have hP1 : 1 ≤ P.1.natDegree := hPT_deg_ge1 P.1 P.2
    have hmul : (UniqueFactorizationMonoid.normalizedFactors (mkM k x)).count P.1 ≤
        (UniqueFactorizationMonoid.normalizedFactors (mkM k x)).count P.1 * P.1.natDegree :=
      Nat.le_mul_of_pos_right _ hP1
    exact hmul.trans (hle_sum.trans hk_le)
  let eFin : S → (P_T → Fin (n + 1)) := fun p P =>
    ⟨eMap p.1 P, Nat.lt_succ_iff.mpr (heMap_le p.1 p.2 P)⟩
  have heFin_inj : Function.Injective eFin := by
    intro ⟨p1, hp1⟩ ⟨p2, hp2⟩ heq
    have hmap : eMap p1 = eMap p2 := by
      funext P
      exact congrArg Fin.val (congrFun heq P)
    exact Subtype.ext (heMap_inj hp1 hp2 hmap)
  let rOf : P_T → ℝ := fun P => q ^ (-ε₀ * (P.1.natDegree : ℝ))
  have hrOf_pos : ∀ P : P_T, 0 < rOf P := fun P => Real.rpow_pos_of_pos hq_pos _
  have hw_eq : ∀ p ∈ S,
      q ^ (-ε₀ * (p.1 : ℝ)) = ∏ P : P_T, (rOf P) ^ (eMap p P) := by
    intro ⟨k, x⟩ hp
    have hp' := Finset.mem_sigma.mp hp
    have hsm : smooth T (mkM k x) := (Finset.mem_filter.mp hp'.2).2
    have hdeg := hK_deg (mkM k x) (hmkM_monic k x) hsm
    rw [hmkM_deg] at hdeg
    have hrpow_prod : ∀ (A : Finset P_T) (g : P_T → ℝ),
        (∏ P ∈ A, q ^ g P) = q ^ (∑ P ∈ A, g P) := by
      intro A g
      induction A using Finset.induction_on with
      | empty => simp
      | @insert a A ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add hq_pos]
    have hterm : ∀ P : P_T, (rOf P) ^ (eMap ⟨k, x⟩ P) =
        q ^ (-ε₀ * ((eMap ⟨k, x⟩ P : ℝ) * (P.1.natDegree : ℝ))) := by
      intro P
      dsimp only [rOf, eMap]
      rw [← Real.rpow_natCast (q ^ (-ε₀ * (P.1.natDegree : ℝ))), ← Real.rpow_mul hq_pos.le]
      congr 1
      ring
    simp_rw [hterm]
    rw [hrpow_prod Finset.univ _, ← Finset.mul_sum]
    congr 2
    have hcast : ((∑ P : P_T, eMap ⟨k, x⟩ P * P.1.natDegree : ℕ) : ℝ) = (k : ℝ) := by
      congr 1
      rw [← Finset.sum_attach P_T] at hdeg
      exact hdeg.symm
    push_cast at hcast
    exact hcast.symm
  have hS_le_pi :
      (∑ p ∈ S, q ^ (-ε₀ * (p.1 : ℝ))) ≤
        ∑ f : P_T → Fin (n + 1), ∏ P : P_T, (rOf P) ^ (f P).1 := by
    calc
      ∑ p ∈ S, q ^ (-ε₀ * (p.1 : ℝ))
        = ∑ p ∈ S, ∏ P : P_T, (rOf P) ^ (eMap p P) := Finset.sum_congr rfl hw_eq
      _ = ∑ p ∈ S.attach, ∏ P : P_T, (rOf P) ^ (eFin p P).1 :=
          (Finset.sum_attach S (fun p => ∏ P : P_T, (rOf P) ^ (eMap p P))).symm
      _ = ∑ f ∈ S.attach.image eFin, ∏ P : P_T, (rOf P) ^ (f P).1 :=
          (Finset.sum_image (f := fun f : P_T → Fin (n + 1) => ∏ P : P_T, (rOf P) ^ (f P).1)
            (fun x _ y _ hxy => heFin_inj hxy)).symm
      _ ≤ ∑ f : P_T → Fin (n + 1), ∏ P : P_T, (rOf P) ^ (f P).1 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
          intro f _ _
          exact Finset.prod_nonneg fun P _ => pow_nonneg (hrOf_pos P).le _
  have hpi_eq :
      (∑ f : P_T → Fin (n + 1), ∏ P : P_T, (rOf P) ^ (f P).1) =
        ∏ P : P_T, ∑ m ∈ Finset.range (n + 1), (rOf P) ^ m := by
    rw [← Fintype.prod_sum (fun P (m : Fin (n + 1)) => (rOf P) ^ m.1)]
    refine Finset.prod_congr rfl fun P _ => ?_
    exact Fin.sum_univ_eq_sum_range (fun m => (rOf P) ^ m) (n + 1)
  have hgeom_le : ∀ P : P_T,
      (∑ m ∈ Finset.range (n + 1), (rOf P) ^ m) ≤ (1 - rOf P)⁻¹ := by
    intro P
    have hr_lt1 : rOf P < 1 := by
      dsimp only [rOf]
      apply Real.rpow_lt_one_of_one_lt_of_neg hq_gt1
      have hP1 : (0 : ℝ) < (P.1.natDegree : ℝ) := by
        exact_mod_cast hPT_deg_ge1 P.1 P.2
      nlinarith
    have hne : rOf P ≠ 1 := hr_lt1.ne
    rw [geom_sum_eq hne]
    have hneg1 : rOf P - 1 < 0 := sub_neg.mpr hr_lt1
    have hnum : 1 - (rOf P) ^ (n + 1) ≤ 1 := by
      have := pow_nonneg (hrOf_pos P).le (n + 1)
      linarith
    have hrw : ((rOf P) ^ (n + 1) - 1) / (rOf P - 1) = (1 - (rOf P) ^ (n + 1)) / (1 - rOf P) := by
      field_simp [hne, sub_ne_zero.mpr hne.symm]
      ring
    rw [hrw, inv_eq_one_div]
    exact div_le_div_of_nonneg_right hnum (sub_pos.mpr hr_lt1).le
  have hprod_le_prod : ∀ {ι : Type _} (A : Finset ι) (f g : ι → ℝ),
      (∀ i ∈ A, 0 ≤ f i) → (∀ i ∈ A, f i ≤ g i) → ∏ i ∈ A, f i ≤ ∏ i ∈ A, g i := by
    intro ι A f g hf hfg
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self _ _))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self _ _)).trans (hfg a (Finset.mem_insert_self _ _)))
  have hprod_le :
      (∏ P : P_T, ∑ m ∈ Finset.range (n + 1), (rOf P) ^ m) ≤
        ∏ P ∈ P_T, (1 - q ^ (-ε₀ * (P.natDegree : ℝ)))⁻¹ := by
    calc
      (∏ P : P_T, ∑ m ∈ Finset.range (n + 1), (rOf P) ^ m)
        ≤ ∏ P : P_T, (1 - rOf P)⁻¹ :=
            hprod_le_prod Finset.univ _ _
              (fun P _ => Finset.sum_nonneg fun m _ => pow_nonneg (hrOf_pos P).le _)
              (fun P _ => hgeom_le P)
      _ = ∏ P ∈ P_T, (1 - q ^ (-ε₀ * (P.natDegree : ℝ)))⁻¹ := by
            rw [← Finset.prod_attach P_T]
            rfl
  let P_small := P_T.filter fun P => P.natDegree < D₀
  let P_large := P_T.filter fun P => ¬ P.natDegree < D₀
  have hP_split :
      (∏ P ∈ P_T, (1 - q ^ (-ε₀ * (P.natDegree : ℝ)))⁻¹) =
        (∏ P ∈ P_small, (1 - q ^ (-ε₀ * (P.natDegree : ℝ)))⁻¹) *
        (∏ P ∈ P_large, (1 - q ^ (-ε₀ * (P.natDegree : ℝ)))⁻¹) :=
    (Finset.prod_filter_mul_prod_filter_not P_T (fun P => P.natDegree < D₀)
      (fun P => (1 - q ^ (-ε₀ * (P.natDegree : ℝ)))⁻¹)).symm
  have hsmall_card : P_small.card ≤ N_small := by
    let B_small : Finset (Σ k : ℕ, Fin k → F) :=
      (Finset.range D₀).sigma fun _ => Finset.univ
    have hB_card : B_small.card = N_small := by
      dsimp only [B_small, N_small]
      simp [Finset.card_sigma]
    let toCode : Polynomial F → Σ k : ℕ, Fin k → F :=
      fun P => ⟨P.natDegree, fun i => P.coeff i.1⟩
    have hrec : ∀ P : Polynomial F, P.Monic → P = mkM P.natDegree (fun i => P.coeff i.1) := by
      intro P hPm
      ext j
      dsimp only [mkM]
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, hcoeff_mkV]
      by_cases hj : j < P.natDegree
      · simp [hj.ne, hj]
      · by_cases hje : j = P.natDegree
        · simp [hje, hPm.coeff_natDegree]
        · have hgt : P.natDegree < j := by omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, hje, hj]
    have htoCode_inj : Set.InjOn toCode (P_small : Set (Polynomial F)) := by
      intro P1 h1 P2 h2 heq
      have hP1m : P1.Monic := (hPT_spec P1 (Finset.mem_filter.mp h1).1).1
      have hP2m : P2.Monic := (hPT_spec P2 (Finset.mem_filter.mp h2).1).1
      rw [hrec P1 hP1m, hrec P2 hP2m]
      exact congrArg (fun p : Σ k : ℕ, Fin k → F => mkM p.1 p.2) heq
    have hsub : P_small.image toCode ⊆ B_small := by
      intro y hy
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hy
      have hlt : P.natDegree < D₀ := (Finset.mem_filter.mp hP).2
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hlt, Finset.mem_univ _⟩
    calc
      P_small.card = (P_small.image toCode).card := (Finset.card_image_of_injOn htoCode_inj).symm
      _ ≤ B_small.card := Finset.card_le_card hsub
      _ = N_small := hB_card
  have hsmall_bound :
      (∏ P ∈ P_small, (1 - q ^ (-ε₀ * (P.natDegree : ℝ)))⁻¹) ≤ C := by
    have hterm_le : ∀ P ∈ P_small,
        (1 - q ^ (-ε₀ * (P.natDegree : ℝ)))⁻¹ ≤ smallFactor := by
      intro P hP
      have hP1 : 1 ≤ P.natDegree := hPT_deg_ge1 P (Finset.mem_filter.mp hP).1
      have hP1r : (1 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hP1
      have hle_exp : -ε₀ * (P.natDegree : ℝ) ≤ -ε₀ := by nlinarith
      have hpow_le : q ^ (-ε₀ * (P.natDegree : ℝ)) ≤ baseR :=
        Real.rpow_le_rpow_of_exponent_le hq_gt1.le hle_exp
      have hpow_pos : 0 < q ^ (-ε₀ * (P.natDegree : ℝ)) :=
        Real.rpow_pos_of_pos hq_pos _
      have hsub_pos : 0 < 1 - q ^ (-ε₀ * (P.natDegree : ℝ)) := by
        linarith [hbaseR_lt1]
      dsimp only [smallFactor]
      exact (inv_le_inv₀ hsub_pos h1m_pos).mpr (by linarith)
    calc
      (∏ P ∈ P_small, (1 - q ^ (-ε₀ * (P.natDegree : ℝ)))⁻¹)
        ≤ ∏ _P ∈ P_small, smallFactor := by
            refine hprod_le_prod P_small _ _ ?_ hterm_le
            intro P hP
            have hP1 : 1 ≤ P.natDegree := hPT_deg_ge1 P (Finset.mem_filter.mp hP).1
            have hP1r : (1 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hP1
            have hlt1 : q ^ (-ε₀ * (P.natDegree : ℝ)) < 1 :=
              Real.rpow_lt_one_of_one_lt_of_neg hq_gt1 (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hε₀) (by linarith))
            exact (inv_pos.mpr (sub_pos.mpr hlt1)).le
      _ = smallFactor ^ P_small.card := Finset.prod_const _
      _ ≤ smallFactor ^ N_small := pow_le_pow_right₀ hsf_ge1 hsmall_card
  have hlarge_bound :
      (∏ P ∈ P_large, (1 - q ^ (-ε₀ * (P.natDegree : ℝ)))⁻¹) ≤ q ^ (ε₀ * (n : ℝ)) := by
    have hterm_le : ∀ P ∈ P_large,
        (1 - q ^ (-ε₀ * (P.natDegree : ℝ)))⁻¹ ≤ q ^ (ε₀ * (P.natDegree : ℝ)) := by
      intro P hP
      have hge : D₀ ≤ P.natDegree := Nat.le_of_not_lt (Finset.mem_filter.mp hP).2
      have hge_r : (D₀ : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hge
      let u : ℝ := q ^ (ε₀ * (P.natDegree : ℝ))
      have hu_ge2 : 2 ≤ u := by
        have : q ^ (ε₀ * (D₀ : ℝ)) ≤ u :=
          Real.rpow_le_rpow_of_exponent_le hq_gt1.le (mul_le_mul_of_nonneg_left hge_r hε₀.le)
        linarith
      have hinv : q ^ (-ε₀ * (P.natDegree : ℝ)) = u⁻¹ := by
        rw [show -ε₀ * (P.natDegree : ℝ) = -(ε₀ * (P.natDegree : ℝ)) by ring]
        exact Real.rpow_neg hq_pos.le _
      rw [hinv]
      have hu_pos : 0 < u := by linarith
      have hu_sub : 1 ≤ u - 1 := by linarith
      have h1u : 1 - u⁻¹ = (u - 1) / u := by field_simp [hu_pos.ne']
      rw [h1u, inv_div]
      exact div_le_self hu_pos.le hu_sub
    have hrpow_prod : ∀ A : Finset (Polynomial F),
        (∏ P ∈ A, q ^ (ε₀ * (P.natDegree : ℝ))) = q ^ (ε₀ * ((∑ P ∈ A, P.natDegree : ℕ) : ℝ)) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | @insert a A ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Nat.cast_add, mul_add,
            Real.rpow_add hq_pos]
    have hsum_le : ∑ P ∈ P_large, P.natDegree ≤ n := by
      calc
        ∑ P ∈ P_large, P.natDegree ≤ ∑ P ∈ P_T, P.natDegree :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ T.natDegree := hPT_sum_deg
        _ ≤ n := hTdeg
    calc
      (∏ P ∈ P_large, (1 - q ^ (-ε₀ * (P.natDegree : ℝ)))⁻¹)
        ≤ ∏ P ∈ P_large, q ^ (ε₀ * (P.natDegree : ℝ)) := by
            refine hprod_le_prod P_large _ _ ?_ hterm_le
            intro P hP
            have hP1 : 1 ≤ P.natDegree := hPT_deg_ge1 P (Finset.mem_filter.mp hP).1
            have hP1r : (1 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hP1
            have hlt1 : q ^ (-ε₀ * (P.natDegree : ℝ)) < 1 :=
              Real.rpow_lt_one_of_one_lt_of_neg hq_gt1 (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hε₀) (by linarith))
            exact (inv_pos.mpr (sub_pos.mpr hlt1)).le
      _ = q ^ (ε₀ * ((∑ P ∈ P_large, P.natDegree : ℕ) : ℝ)) := hrpow_prod P_large
      _ ≤ q ^ (ε₀ * (n : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le hq_gt1.le ?_
            gcongr
  have hcount_le_sum :
      (count n T : ℝ) ≤ q ^ (ε₀ * (n : ℝ)) * ∑ p ∈ S, q ^ (-ε₀ * (p.1 : ℝ)) := by
    rw [hcount_eq, Finset.mul_sum]
    have hS_sum : (S.card : ℝ) = ∑ _p ∈ S, (1 : ℝ) := by simp
    rw [hS_sum]
    refine Finset.sum_le_sum fun ⟨k, x⟩ hp => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp).1)
    have hk_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
    rw [← Real.rpow_add hq_pos]
    have hnonneg : 0 ≤ ε₀ * (n : ℝ) + -ε₀ * (k : ℝ) := by
      have := mul_le_mul_of_nonneg_left hk_r hε₀.le
      linarith
    exact Real.one_le_rpow hq_gt1.le hnonneg
  have hfinal_prod :
      (∏ P ∈ P_T, (1 - q ^ (-ε₀ * (P.natDegree : ℝ)))⁻¹) ≤ C * q ^ (ε₀ * (n : ℝ)) := by
    rw [hP_split]
    have hl_nn : 0 ≤ ∏ P ∈ P_large, (1 - q ^ (-ε₀ * (P.natDegree : ℝ)))⁻¹ :=
      Finset.prod_nonneg fun P hP => by
        have hP1 : (1 : ℝ) ≤ (P.natDegree : ℝ) := by
          exact_mod_cast hPT_deg_ge1 P (Finset.mem_filter.mp hP).1
        have hlt1 : q ^ (-ε₀ * (P.natDegree : ℝ)) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg hq_gt1
            (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hε₀) (by linarith))
        exact (inv_pos.mpr (sub_pos.mpr hlt1)).le
    exact mul_le_mul hsmall_bound hlarge_bound hl_nn hC_pos.le
  calc
    (count n T : ℝ)
      ≤ q ^ (ε₀ * (n : ℝ)) * ∑ p ∈ S, q ^ (-ε₀ * (p.1 : ℝ)) := hcount_le_sum
    _ ≤ q ^ (ε₀ * (n : ℝ)) * (∏ P ∈ P_T, (1 - q ^ (-ε₀ * (P.natDegree : ℝ)))⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hq_pos _).le
          exact hS_le_pi.trans (hpi_eq.le.trans hprod_le)
    _ ≤ q ^ (ε₀ * (n : ℝ)) * (C * q ^ (ε₀ * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hfinal_prod (Real.rpow_pos_of_pos hq_pos _).le
    _ = C * q ^ (ε * (n : ℝ)) := by
          have hrw : q ^ (ε₀ * (n : ℝ)) * q ^ (ε₀ * (n : ℝ)) = q ^ (ε * (n : ℝ)) := by
            rw [← Real.rpow_add hq_pos]
            congr 1
            dsimp only [ε₀]
            ring
          rw [mul_left_comm, hrw]
