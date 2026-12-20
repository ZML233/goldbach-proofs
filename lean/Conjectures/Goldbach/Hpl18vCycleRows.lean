import Mathlib

private def sdiffCard (A B : Finset ℕ) : ℕ :=
  (A \ B).card + (B \ A).card

private lemma sdiffCard_comm (A B : Finset ℕ) : sdiffCard A B = sdiffCard B A := by
  simp only [sdiffCard, add_comm]

private lemma card_add_card_eq_two_inter_add_sdiffCard (A B : Finset ℕ) :
    A.card + B.card = 2 * (A ∩ B).card + sdiffCard A B := by
  classical
  have h1 : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have h2 : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
  have h3 : (B ∩ A).card = (A ∩ B).card := by rw [Finset.inter_comm]
  unfold sdiffCard
  omega

private lemma sdiffCard_pairwise_props {m : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ Finset.range m) (hB : B ⊆ Finset.range m) :
    A.card ≤ m ∧ Nat.dist A.card B.card ≤ sdiffCard A B ∧
      sdiffCard A B ≤ A.card + B.card ∧
      sdiffCard A B + A.card + B.card ≤ 2 * m ∧
      Even (A.card + B.card + sdiffCard A B) := by
  classical
  have h1 := card_add_card_eq_two_inter_add_sdiffCard A B
  have h2 : (A ∪ B).card + (A ∩ B).card = A.card + B.card := Finset.card_union_add_card_inter A B
  have hA_le : A.card ≤ m := by
    simpa [Finset.card_range] using Finset.card_le_card hA
  have hU_le : (A ∪ B).card ≤ m := by
    simpa [Finset.card_range] using Finset.card_le_card (Finset.union_subset hA hB)
  have hI_le_A : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have hI_le_B : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  refine ⟨hA_le, ?_, ?_, ?_, ?_⟩
  · unfold Nat.dist
    omega
  · omega
  · omega
  · refine ⟨(A ∪ B).card, ?_⟩
    omega

private lemma even_path_flips (P : ℕ → Prop) [∀ i, Decidable (P i)] :
    ∀ k : ℕ, Even ((∑ i ∈ Finset.range k,
      if (P i ↔ P (i + 1)) then (0 : ℕ) else 1) +
      (if (P 0 ↔ P k) then (0 : ℕ) else 1)) := by
  intro k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    obtain ⟨t, ht⟩ := ih
    by_cases h0 : P 0 <;> by_cases hk : P k <;> by_cases hk1 : P (k + 1)
    all_goals
      simp only [h0, hk, hk1, iff_true, iff_false, not_true_eq_false, ↓reduceIte] at ht ⊢
    all_goals
      first
      | exact ⟨t, by omega⟩
      | exact ⟨t + 1, by omega⟩

private lemma cycle_rows_forward {n m : ℕ} {a d : ℕ → ℕ} (hn : 3 ≤ n)
    (hX : ∃ X : ℕ → Finset ℕ, ∀ i ∈ Finset.range n,
      X i ⊆ Finset.range m ∧ (X i).card = a i ∧
      sdiffCard (X i) (X ((i + 1) % n)) = d i) :
    (∀ i ∈ Finset.range n, a i ≤ m ∧ Nat.dist (a i) (a ((i + 1) % n)) ≤ d i ∧
      d i ≤ a i + a ((i + 1) % n) ∧ d i + a i + a ((i + 1) % n) ≤ 2 * m ∧
      Even (a i + a ((i + 1) % n) + d i)) ∧
    ∀ H : Finset ℕ, H ⊆ Finset.range n → Odd H.card →
      (∑ i ∈ H, d i) + (∑ i ∈ Finset.range n \ H, (m - d i)) ≤ (n - 1) * m := by
  classical
  obtain ⟨X, hX⟩ := hX
  have hj_mem : ∀ i ∈ Finset.range n, (i + 1) % n ∈ Finset.range n := by
    intro i _
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  refine ⟨?_, ?_⟩
  · intro i hi
    have hXi := hX i hi
    have hXj := hX ((i + 1) % n) (hj_mem i hi)
    have hp := sdiffCard_pairwise_props hXi.1 hXj.1
    rw [hXi.2.1, hXj.2.1, hXi.2.2] at hp
    exact hp
  · intro H hHV hHodd
    let e : ℕ → ℕ → ℕ := fun i r =>
      if (r ∈ X i ↔ r ∈ X ((i + 1) % n)) then 0 else 1
    have hd_eq : ∀ i ∈ Finset.range n, d i = ∑ r ∈ Finset.range m, e i r := by
      intro i hi
      have hXi := hX i hi
      have hXj := hX ((i + 1) % n) (hj_mem i hi)
      rw [← hXi.2.2]
      unfold sdiffCard
      have hsub1 : X i \ X ((i + 1) % n) =
          (Finset.range m).filter (fun r => r ∈ X i ∧ r ∉ X ((i + 1) % n)) := by
        ext r
        simp only [Finset.mem_sdiff, Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨hXi.1 h1, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
      have hsub2 : X ((i + 1) % n) \ X i =
          (Finset.range m).filter (fun r => r ∈ X ((i + 1) % n) ∧ r ∉ X i) := by
        ext r
        simp only [Finset.mem_sdiff, Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨hXj.1 h1, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
      rw [hsub1, hsub2, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro r _
      by_cases h1 : r ∈ X i <;> by_cases h2 : r ∈ X ((i + 1) % n) <;> simp [e, h1, h2]
    have hmd_eq : ∀ i ∈ Finset.range n, m - d i = ∑ r ∈ Finset.range m, (1 - e i r) := by
      intro i hi
      rw [hd_eq i hi]
      have hadd : (∑ r ∈ Finset.range m, e i r) + (∑ r ∈ Finset.range m, (1 - e i r)) = m := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∑ r ∈ Finset.range m, (e i r + (1 - e i r)) = ∑ _r ∈ Finset.range m, 1 := by
          refine Finset.sum_congr rfl ?_
          intro r _
          have he : e i r ≤ 1 := by simp only [e]; split_ifs <;> omega
          omega
        rw [h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      omega
    have heven_row : ∀ r ∈ Finset.range m, Even (∑ i ∈ Finset.range n, e i r) := by
      intro r _
      have hsplit : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_insert]
        omega
      have hn1_not : n - 1 ∉ Finset.range (n - 1) := by simp
      rw [hsplit, Finset.sum_insert hn1_not, add_comm]
      have hsum_eq :
          (∑ i ∈ Finset.range (n - 1), e i r) =
          ∑ i ∈ Finset.range (n - 1), (if (r ∈ X i ↔ r ∈ X (i + 1)) then 0 else 1) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hi_lt : i < n - 1 := Finset.mem_range.mp hi
        have hmod : (i + 1) % n = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [e, hmod]
      have hlast : e (n - 1) r = if (r ∈ X 0 ↔ r ∈ X (n - 1)) then 0 else 1 := by
        have hmod : (n - 1 + 1) % n = 0 := by
          have : n - 1 + 1 = n := by omega
          rw [this, Nat.mod_self]
        simp only [e, hmod]
        by_cases h1 : r ∈ X (n - 1) <;> by_cases h2 : r ∈ X 0 <;> simp [h1, h2]
      rw [hsum_eq, hlast]
      exact even_path_flips (fun i => r ∈ X i) (n - 1)
    have hrow_bound : ∀ r ∈ Finset.range m,
        (∑ i ∈ H, e i r) + (∑ i ∈ Finset.range n \ H, (1 - e i r)) ≤ n - 1 := by
      intro r hr
      have hle_H : (∑ i ∈ H, e i r) ≤ H.card := by
        calc
          ∑ i ∈ H, e i r ≤ ∑ _i ∈ H, 1 := Finset.sum_le_sum (fun i _ => by
            simp only [e]; split_ifs <;> omega)
          _ = H.card := by simp
      have hle_C : (∑ i ∈ Finset.range n \ H, (1 - e i r)) ≤ (Finset.range n \ H).card := by
        calc
          ∑ i ∈ Finset.range n \ H, (1 - e i r) ≤ ∑ _i ∈ Finset.range n \ H, 1 :=
            Finset.sum_le_sum (fun _ _ => by omega)
          _ = (Finset.range n \ H).card := by simp
      have hcard_sum : H.card + (Finset.range n \ H).card = n := by
        have := Finset.card_sdiff_add_card_eq_card hHV
        rw [Finset.card_range] at this
        omega
      have hle_n : (∑ i ∈ H, e i r) + (∑ i ∈ Finset.range n \ H, (1 - e i r)) ≤ n := by omega
      by_contra hgt
      have heq_n : (∑ i ∈ H, e i r) + (∑ i ∈ Finset.range n \ H, (1 - e i r)) = n := by omega
      have heq_H : ∑ i ∈ H, e i r = H.card := by omega
      have heq_C : ∑ i ∈ Finset.range n \ H, (1 - e i r) = (Finset.range n \ H).card := by omega
      have hall_H : ∀ i ∈ H, e i r = 1 := by
        intro i hi
        by_contra hne
        have he0 : e i r = 0 := by
          have : e i r ≤ 1 := by simp only [e]; split_ifs <;> omega
          omega
        have hlt : ∑ k ∈ H, e k r < ∑ _k ∈ H, 1 :=
          Finset.sum_lt_sum (fun k _ => by simp only [e]; split_ifs <;> omega)
            ⟨i, hi, by omega⟩
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at hlt
        omega
      have hall_C : ∀ i ∈ Finset.range n \ H, e i r = 0 := by
        intro i hi
        by_contra hne
        have he1 : e i r = 1 := by
          have : e i r ≤ 1 := by simp only [e]; split_ifs <;> omega
          omega
        have hlt : ∑ k ∈ Finset.range n \ H, (1 - e k r) < ∑ _k ∈ Finset.range n \ H, 1 :=
          Finset.sum_lt_sum (fun _ _ => by omega) ⟨i, hi, by omega⟩
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at hlt
        omega
      have htot : ∑ i ∈ Finset.range n, e i r = H.card := by
        rw [← Finset.sum_sdiff hHV]
        have h1 : ∑ i ∈ Finset.range n \ H, e i r = 0 :=
          Finset.sum_eq_zero (fun i hi => hall_C i hi)
        have h2 : ∑ i ∈ H, e i r = H.card := by
          calc
            ∑ i ∈ H, e i r = ∑ _i ∈ H, 1 := Finset.sum_congr rfl (fun i hi => hall_H i hi)
            _ = H.card := by simp
        omega
      have hev := heven_row r hr
      rw [htot] at hev
      obtain ⟨t1, ht1⟩ := hev
      obtain ⟨t2, ht2⟩ := hHodd
      omega
    calc
      (∑ i ∈ H, d i) + (∑ i ∈ Finset.range n \ H, (m - d i))
        = (∑ i ∈ H, ∑ r ∈ Finset.range m, e i r) +
          (∑ i ∈ Finset.range n \ H, ∑ r ∈ Finset.range m, (1 - e i r)) := by
          rw [Finset.sum_congr rfl (fun i hi => hd_eq i (hHV hi)),
            Finset.sum_congr rfl (fun i hi => hmd_eq i (Finset.mem_sdiff.mp hi).1)]
      _ = (∑ r ∈ Finset.range m, ∑ i ∈ H, e i r) +
          (∑ r ∈ Finset.range m, ∑ i ∈ Finset.range n \ H, (1 - e i r)) := by
          rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range n \ H)]
      _ = ∑ r ∈ Finset.range m, ((∑ i ∈ H, e i r) + (∑ i ∈ Finset.range n \ H, (1 - e i r))) := by
          rw [← Finset.sum_add_distrib]
      _ ≤ ∑ _r ∈ Finset.range m, (n - 1) := Finset.sum_le_sum hrow_bound
      _ = (n - 1) * m := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

private lemma pair_dist_le_m {m a b d : ℕ}
    (h1 : d ≤ a + b) (h2 : d + a + b ≤ 2 * m) : d ≤ m := by
  omega

private lemma blocks_eight (m n0 n1 n2 n3 n4 n5 n6 n7 : ℕ)
    (hsum : n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 = m) :
    ∃ Y0 Y1 Y2 : Finset ℕ,
      Y0 ⊆ Finset.range m ∧ Y1 ⊆ Finset.range m ∧ Y2 ⊆ Finset.range m ∧
      Y0.card = n1 + n2 + n5 + n7 ∧
      Y1.card = n1 + n3 + n4 + n7 ∧
      Y2.card = n1 + n3 + n5 + n6 ∧
      sdiffCard Y0 Y1 = n2 + n3 + n4 + n5 ∧
      sdiffCard Y1 Y2 = n4 + n5 + n6 + n7 ∧
      sdiffCard Y2 Y0 = n2 + n3 + n6 + n7 := by
  classical
  let s1 := n0
  let s2 := s1 + n1
  let s3 := s2 + n2
  let s4 := s3 + n3
  let s5 := s4 + n4
  let s6 := s5 + n5
  let s7 := s6 + n6
  let s8 := s7 + n7
  let B1 := Finset.Ico s1 s2
  let B2 := Finset.Ico s2 s3
  let B3 := Finset.Ico s3 s4
  let B4 := Finset.Ico s4 s5
  let B5 := Finset.Ico s5 s6
  let B6 := Finset.Ico s6 s7
  let B7 := Finset.Ico s7 s8
  have hIco_disj : ∀ a b c d : ℕ, b ≤ c → Disjoint (Finset.Ico a b) (Finset.Ico c d) := by
    intro a b c d hbc
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have := (Finset.mem_Ico.mp hx1).2
    have := (Finset.mem_Ico.mp hx2).1
    omega
  have hcardB : B1.card = n1 ∧ B2.card = n2 ∧ B3.card = n3 ∧ B4.card = n4 ∧
      B5.card = n5 ∧ B6.card = n6 ∧ B7.card = n7 := by
    simp only [B1, B2, B3, B4, B5, B6, B7, Nat.card_Ico, s1, s2, s3, s4, s5, s6, s7, s8]
    omega
  have hsubR : ∀ u v : ℕ, v ≤ m → Finset.Ico u v ⊆ Finset.range m := by
    intro u v hvm x hx
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hx).2 hvm)
  let Y0 := B1 ∪ B2 ∪ B5 ∪ B7
  let Y1 := B1 ∪ B3 ∪ B4 ∪ B7
  let Y2 := B1 ∪ B3 ∪ B5 ∪ B6
  have hcard_union4 : ∀ P Q R S : Finset ℕ,
      Disjoint P Q → Disjoint P R → Disjoint P S →
      Disjoint Q R → Disjoint Q S → Disjoint R S →
      (P ∪ Q ∪ R ∪ S).card = P.card + Q.card + R.card + S.card := by
    intro P Q R S hPQ hPR hPS hQR hQS hRS
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact hPQ
    · exact Finset.disjoint_union_left.mpr ⟨hPR, hQR⟩
    · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hPS, hQS⟩, hRS⟩
  have hcard_union2 : ∀ P Q : Finset ℕ, Disjoint P Q → (P ∪ Q).card = P.card + Q.card :=
    fun P Q h => Finset.card_union_of_disjoint h
  have hB12 : Disjoint B1 B2 := hIco_disj _ _ _ _ (by omega)
  have hB13 : Disjoint B1 B3 := hIco_disj _ _ _ _ (by omega)
  have hB14 : Disjoint B1 B4 := hIco_disj _ _ _ _ (by omega)
  have hB15 : Disjoint B1 B5 := hIco_disj _ _ _ _ (by omega)
  have hB16 : Disjoint B1 B6 := hIco_disj _ _ _ _ (by omega)
  have hB17 : Disjoint B1 B7 := hIco_disj _ _ _ _ (by omega)
  have hB23 : Disjoint B2 B3 := hIco_disj _ _ _ _ (by omega)
  have hB24 : Disjoint B2 B4 := hIco_disj _ _ _ _ (by omega)
  have hB25 : Disjoint B2 B5 := hIco_disj _ _ _ _ (by omega)
  have hB26 : Disjoint B2 B6 := hIco_disj _ _ _ _ (by omega)
  have hB27 : Disjoint B2 B7 := hIco_disj _ _ _ _ (by omega)
  have hB34 : Disjoint B3 B4 := hIco_disj _ _ _ _ (by omega)
  have hB35 : Disjoint B3 B5 := hIco_disj _ _ _ _ (by omega)
  have hB36 : Disjoint B3 B6 := hIco_disj _ _ _ _ (by omega)
  have hB37 : Disjoint B3 B7 := hIco_disj _ _ _ _ (by omega)
  have hB45 : Disjoint B4 B5 := hIco_disj _ _ _ _ (by omega)
  have hB46 : Disjoint B4 B6 := hIco_disj _ _ _ _ (by omega)
  have hB47 : Disjoint B4 B7 := hIco_disj _ _ _ _ (by omega)
  have hB56 : Disjoint B5 B6 := hIco_disj _ _ _ _ (by omega)
  have hB57 : Disjoint B5 B7 := hIco_disj _ _ _ _ (by omega)
  have hB67 : Disjoint B6 B7 := hIco_disj _ _ _ _ (by omega)
  refine ⟨Y0, Y1, Y2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.union_subset (Finset.union_subset (Finset.union_subset
      (hsubR _ _ (by omega)) (hsubR _ _ (by omega))) (hsubR _ _ (by omega))) (hsubR _ _ (by omega))
  · exact Finset.union_subset (Finset.union_subset (Finset.union_subset
      (hsubR _ _ (by omega)) (hsubR _ _ (by omega))) (hsubR _ _ (by omega))) (hsubR _ _ (by omega))
  · exact Finset.union_subset (Finset.union_subset (Finset.union_subset
      (hsubR _ _ (by omega)) (hsubR _ _ (by omega))) (hsubR _ _ (by omega))) (hsubR _ _ (by omega))
  · rw [hcard_union4 B1 B2 B5 B7 hB12 hB15 hB17 hB25 hB27 hB57]; omega
  · rw [hcard_union4 B1 B3 B4 B7 hB13 hB14 hB17 hB34 hB37 hB47]; omega
  · rw [hcard_union4 B1 B3 B5 B6 hB13 hB15 hB16 hB35 hB36 hB56]; omega
  · unfold sdiffCard
    have h01 : Y0 \ Y1 = B2 ∪ B5 := by
      ext x
      simp only [Y0, Y1, B1, B2, B3, B4, B5, B7, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_Ico]
      omega
    have h10 : Y1 \ Y0 = B3 ∪ B4 := by
      ext x
      simp only [Y0, Y1, B1, B2, B3, B4, B5, B7, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_Ico]
      omega
    rw [h01, h10, hcard_union2 B2 B5 hB25, hcard_union2 B3 B4 hB34]
    omega
  · unfold sdiffCard
    have h12 : Y1 \ Y2 = B4 ∪ B7 := by
      ext x
      simp only [Y1, Y2, B1, B3, B4, B5, B6, B7, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_Ico]
      omega
    have h21 : Y2 \ Y1 = B5 ∪ B6 := by
      ext x
      simp only [Y1, Y2, B1, B3, B4, B5, B6, B7, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_Ico]
      omega
    rw [h12, h21, hcard_union2 B4 B7 hB47, hcard_union2 B5 B6 hB56]
    omega
  · unfold sdiffCard
    have h20 : Y2 \ Y0 = B3 ∪ B6 := by
      ext x
      simp only [Y0, Y2, B1, B2, B3, B5, B6, B7, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_Ico]
      omega
    have h02 : Y0 \ Y2 = B2 ∪ B7 := by
      ext x
      simp only [Y0, Y2, B1, B2, B3, B5, B6, B7, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_Ico]
      omega
    rw [h20, h02, hcard_union2 B3 B6 hB36, hcard_union2 B2 B7 hB27]
    omega

private lemma cycle_rows_three {m a0 a1 a2 d0 d1 d2 : ℕ}
    (ha0 : a0 ≤ m) (ha1 : a1 ≤ m) (ha2 : a2 ≤ m)
    (hd0_lo : Nat.dist a0 a1 ≤ d0) (hd0_hi : d0 ≤ a0 + a1)
    (hd0_sum : d0 + a0 + a1 ≤ 2 * m) (hd0_ev : Even (a0 + a1 + d0))
    (hd1_lo : Nat.dist a1 a2 ≤ d1) (hd1_hi : d1 ≤ a1 + a2)
    (hd1_sum : d1 + a1 + a2 ≤ 2 * m) (hd1_ev : Even (a1 + a2 + d1))
    (hd2_lo : Nat.dist a2 a0 ≤ d2) (hd2_hi : d2 ≤ a2 + a0)
    (hd2_sum : d2 + a2 + a0 ≤ 2 * m) (hd2_ev : Even (a2 + a0 + d2))
    (htri0 : d0 ≤ d1 + d2) (htri1 : d1 ≤ d2 + d0)
    (htri2 : d2 ≤ d0 + d1) (htrisum : d0 + d1 + d2 ≤ 2 * m) :
    ∃ Y0 Y1 Y2 : Finset ℕ,
      Y0 ⊆ Finset.range m ∧ Y1 ⊆ Finset.range m ∧ Y2 ⊆ Finset.range m ∧
      Y0.card = a0 ∧ Y1.card = a1 ∧ Y2.card = a2 ∧
      sdiffCard Y0 Y1 = d0 ∧ sdiffCard Y1 Y2 = d1 ∧ sdiffCard Y2 Y0 = d2 := by
  classical
  have hd0_a : (a0 : ℤ) - a1 ≤ d0 ∧ (a1 : ℤ) - a0 ≤ d0 := by
    unfold Nat.dist at hd0_lo; omega
  have hd1_a : (a1 : ℤ) - a2 ≤ d1 ∧ (a2 : ℤ) - a1 ≤ d1 := by
    unfold Nat.dist at hd1_lo; omega
  have hd2_a : (a2 : ℤ) - a0 ≤ d2 ∧ (a0 : ℤ) - a2 ≤ d2 := by
    unfold Nat.dist at hd2_lo; omega
  clear hd0_lo hd1_lo hd2_lo
  obtain ⟨k0, hk0⟩ := hd0_ev
  obtain ⟨k1, hk1⟩ := hd1_ev
  obtain ⟨k2, hk2⟩ := hd2_ev
  have hk0Z : (a0 : ℤ) + a1 + d0 = 2 * (k0 : ℤ) := by omega
  have hk1Z : (a1 : ℤ) + a2 + d1 = 2 * (k1 : ℤ) := by omega
  have hk2Z : (a2 : ℤ) + a0 + d2 = 2 * (k2 : ℤ) := by omega
  obtain ⟨p010, hp010⟩ : ∃ p : ℤ, 2 * p = (d0 : ℤ) + d1 - d2 :=
    ⟨((d0 : ℤ) + d1 - d2) / 2, by omega⟩
  obtain ⟨p001, hp001⟩ : ∃ p : ℤ, 2 * p = (d1 : ℤ) + d2 - d0 :=
    ⟨((d1 : ℤ) + d2 - d0) / 2, by omega⟩
  obtain ⟨p100, hp100⟩ : ∃ p : ℤ, 2 * p = (d2 : ℤ) + d0 - d1 :=
    ⟨((d2 : ℤ) + d0 - d1) / 2, by omega⟩
  obtain ⟨p000, hp000⟩ : ∃ p : ℤ, 2 * p = 2 * (m : ℤ) - d0 - d1 - d2 :=
    ⟨(m : ℤ) - ((d0 : ℤ) + d1 + d2) / 2, by omega⟩
  obtain ⟨c1, hc1⟩ : ∃ c : ℤ, 2 * c = (a1 : ℤ) + a2 - d1 - 2 * p100 :=
    ⟨((a1 : ℤ) + a2 - d1) / 2 - p100, by omega⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℤ, 2 * c = (a2 : ℤ) + a0 - d2 - 2 * p010 :=
    ⟨((a2 : ℤ) + a0 - d2) / 2 - p010, by omega⟩
  obtain ⟨c3, hc3⟩ : ∃ c : ℤ, 2 * c = (a0 : ℤ) + a1 - d0 - 2 * p001 :=
    ⟨((a0 : ℤ) + a1 - d0) / 2 - p001, by omega⟩
  have hZ :
      (d0 : ℤ) ≤ a0 + a1 ∧ (d0 : ℤ) + a0 + a1 ≤ 2 * m ∧
      (d1 : ℤ) ≤ a1 + a2 ∧ (d1 : ℤ) + a1 + a2 ≤ 2 * m ∧
      (d2 : ℤ) ≤ a2 + a0 ∧ (d2 : ℤ) + a2 + a0 ≤ 2 * m ∧
      (d0 : ℤ) ≤ d1 + d2 ∧ (d1 : ℤ) ≤ d2 + d0 ∧
      (d2 : ℤ) ≤ d0 + d1 ∧ (d0 : ℤ) + d1 + d2 ≤ 2 * m := by
    refine ⟨by exact_mod_cast hd0_hi, by exact_mod_cast hd0_sum,
      by exact_mod_cast hd1_hi, by exact_mod_cast hd1_sum,
      by exact_mod_cast hd2_hi, by exact_mod_cast hd2_sum,
      by exact_mod_cast htri0, by exact_mod_cast htri1,
      by exact_mod_cast htri2, by exact_mod_cast htrisum⟩
  obtain ⟨z0, hz0_ge0, hz0_ge1, hz0_ge2, hz0_ge3, hz0_le0, hz0_le1, hz0_le2, hz0_le3⟩ :
      ∃ z0 : ℤ, 0 ≤ z0 ∧ c1 ≤ z0 ∧ c2 ≤ z0 ∧ c3 ≤ z0 ∧
        z0 ≤ p000 ∧ z0 ≤ c1 + p100 ∧ z0 ≤ c2 + p010 ∧ z0 ≤ c3 + p001 := by
    refine ⟨max 0 (max c1 (max c2 c3)),
      le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _),
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _),
      max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith))),
      max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith))),
      max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith))),
      max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))⟩
  obtain ⟨n0, h0⟩ : ∃ n : ℕ, (n : ℤ) = p000 - z0 :=
    ⟨(p000 - z0).toNat, Int.toNat_of_nonneg (by linarith)⟩
  obtain ⟨n1, h1⟩ : ∃ n : ℕ, (n : ℤ) = z0 :=
    ⟨z0.toNat, Int.toNat_of_nonneg hz0_ge0⟩
  obtain ⟨n2, h2⟩ : ∃ n : ℕ, (n : ℤ) = z0 - c1 :=
    ⟨(z0 - c1).toNat, Int.toNat_of_nonneg (by linarith)⟩
  obtain ⟨n3, h3⟩ : ∃ n : ℕ, (n : ℤ) = p100 - (z0 - c1) :=
    ⟨(p100 - (z0 - c1)).toNat, Int.toNat_of_nonneg (by linarith)⟩
  obtain ⟨n4, h4⟩ : ∃ n : ℕ, (n : ℤ) = z0 - c2 :=
    ⟨(z0 - c2).toNat, Int.toNat_of_nonneg (by linarith)⟩
  obtain ⟨n5, h5⟩ : ∃ n : ℕ, (n : ℤ) = p010 - (z0 - c2) :=
    ⟨(p010 - (z0 - c2)).toNat, Int.toNat_of_nonneg (by linarith)⟩
  obtain ⟨n6, h6⟩ : ∃ n : ℕ, (n : ℤ) = z0 - c3 :=
    ⟨(z0 - c3).toNat, Int.toNat_of_nonneg (by linarith)⟩
  obtain ⟨n7, h7⟩ : ∃ n : ℕ, (n : ℤ) = p001 - (z0 - c3) :=
    ⟨(p001 - (z0 - c3)).toNat, Int.toNat_of_nonneg (by linarith)⟩
  have hsum : n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 = m := by
    exact_mod_cast (by linarith : (n0 : ℤ) + n1 + n2 + n3 + n4 + n5 + n6 + n7 = m)
  have ha0' : n1 + n2 + n5 + n7 = a0 := by
    exact_mod_cast (by linarith : (n1 : ℤ) + n2 + n5 + n7 = a0)
  have ha1' : n1 + n3 + n4 + n7 = a1 := by
    exact_mod_cast (by linarith : (n1 : ℤ) + n3 + n4 + n7 = a1)
  have ha2' : n1 + n3 + n5 + n6 = a2 := by
    exact_mod_cast (by linarith : (n1 : ℤ) + n3 + n5 + n6 = a2)
  have hd0' : n2 + n3 + n4 + n5 = d0 := by
    exact_mod_cast (by linarith : (n2 : ℤ) + n3 + n4 + n5 = d0)
  have hd1' : n4 + n5 + n6 + n7 = d1 := by
    exact_mod_cast (by linarith : (n4 : ℤ) + n5 + n6 + n7 = d1)
  have hd2' : n2 + n3 + n6 + n7 = d2 := by
    exact_mod_cast (by linarith : (n2 : ℤ) + n3 + n6 + n7 = d2)
  obtain ⟨Y0, Y1, Y2, hY0R, hY1R, hY2R, hY0c, hY1c, hY2c, hd0, hd1, hd2⟩ :=
    blocks_eight m n0 n1 n2 n3 n4 n5 n6 n7 hsum
  exact ⟨Y0, Y1, Y2, hY0R, hY1R, hY2R,
    hY0c.trans ha0', hY1c.trans ha1', hY2c.trans ha2',
    hd0.trans hd0', hd1.trans hd1', hd2.trans hd2'⟩

private lemma align_pair {m : ℕ} {A1 B1 A2 B2 : Finset ℕ}
    (hA1 : A1 ⊆ Finset.range m) (hB1 : B1 ⊆ Finset.range m)
    (hA2 : A2 ⊆ Finset.range m) (hB2 : B2 ⊆ Finset.range m)
    (hcardA : A1.card = A2.card) (hcardB : B1.card = B2.card)
    (hsdiff : sdiffCard A1 B1 = sdiffCard A2 B2) :
    ∃ f : ℕ → ℕ, Function.Injective f ∧
      (∀ x ∈ Finset.range m, f x ∈ Finset.range m) ∧
      A2.image f = A1 ∧ B2.image f = B1 := by
  classical
  let R := Finset.range m
  let P0 := A1 ∩ B1
  let P1 := A1 \ B1
  let P2 := B1 \ A1
  let P3 := R \ (A1 ∪ B1)
  let Q0 := A2 ∩ B2
  let Q1 := A2 \ B2
  let Q2 := B2 \ A2
  let Q3 := R \ (A2 ∪ B2)
  have hI1 := card_add_card_eq_two_inter_add_sdiffCard A1 B1
  have hI2 := card_add_card_eq_two_inter_add_sdiffCard A2 B2
  have hcard0 : Q0.card = P0.card := by
    show (A2 ∩ B2).card = (A1 ∩ B1).card
    omega
  have hcard1 : Q1.card = P1.card := by
    have h1 := Finset.card_sdiff_add_card_inter A1 B1
    have h2 := Finset.card_sdiff_add_card_inter A2 B2
    show (A2 \ B2).card = (A1 \ B1).card
    omega
  have hcard2 : Q2.card = P2.card := by
    have h1 := Finset.card_sdiff_add_card_inter B1 A1
    have h2 := Finset.card_sdiff_add_card_inter B2 A2
    have h1' : (B1 ∩ A1).card = (A1 ∩ B1).card := by rw [Finset.inter_comm]
    have h2' : (B2 ∩ A2).card = (A2 ∩ B2).card := by rw [Finset.inter_comm]
    show (B2 \ A2).card = (B1 \ A1).card
    omega
  have hcard3 : Q3.card = P3.card := by
    have hu1 := Finset.card_union_add_card_inter A1 B1
    have hu2 := Finset.card_union_add_card_inter A2 B2
    have hs1 := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hA1 hB1)
    have hs2 := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hA2 hB2)
    show (Finset.range m \ (A2 ∪ B2)).card = (Finset.range m \ (A1 ∪ B1)).card
    omega
  let e0 : Q0 ≃ P0 := Finset.equivOfCardEq hcard0
  let e1 : Q1 ≃ P1 := Finset.equivOfCardEq hcard1
  let e2 : Q2 ≃ P2 := Finset.equivOfCardEq hcard2
  let e3 : Q3 ≃ P3 := Finset.equivOfCardEq hcard3
  let f : ℕ → ℕ := fun x =>
    if h0 : x ∈ Q0 then (e0 ⟨x, h0⟩).1
    else if h1 : x ∈ Q1 then (e1 ⟨x, h1⟩).1
    else if h2 : x ∈ Q2 then (e2 ⟨x, h2⟩).1
    else if h3 : x ∈ Q3 then (e3 ⟨x, h3⟩).1
    else x
  let g : ℕ → ℕ := fun y =>
    if h0 : y ∈ P0 then (e0.symm ⟨y, h0⟩).1
    else if h1 : y ∈ P1 then (e1.symm ⟨y, h1⟩).1
    else if h2 : y ∈ P2 then (e2.symm ⟨y, h2⟩).1
    else if h3 : y ∈ P3 then (e3.symm ⟨y, h3⟩).1
    else y
  have hP0_sub : P0 ⊆ R := fun x hx => hA1 (Finset.mem_inter.mp hx).1
  have hP1_sub : P1 ⊆ R := fun x hx => hA1 (Finset.mem_sdiff.mp hx).1
  have hP2_sub : P2 ⊆ R := fun x hx => hB1 (Finset.mem_sdiff.mp hx).1
  have hP3_sub : P3 ⊆ R := fun x hx => (Finset.mem_sdiff.mp hx).1
  have hQ_disj : ∀ x,
      (x ∈ Q0 → x ∉ Q1 ∧ x ∉ Q2 ∧ x ∉ Q3) ∧
      (x ∈ Q1 → x ∉ Q0 ∧ x ∉ Q2 ∧ x ∉ Q3) ∧
      (x ∈ Q2 → x ∉ Q0 ∧ x ∉ Q1 ∧ x ∉ Q3) ∧
      (x ∈ Q3 → x ∉ Q0 ∧ x ∉ Q1 ∧ x ∉ Q2) := by
    intro x
    simp only [Q0, Q1, Q2, Q3, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hP_disj : ∀ y,
      (y ∈ P0 → y ∉ P1 ∧ y ∉ P2 ∧ y ∉ P3) ∧
      (y ∈ P1 → y ∉ P0 ∧ y ∉ P2 ∧ y ∉ P3) ∧
      (y ∈ P2 → y ∉ P0 ∧ y ∉ P1 ∧ y ∉ P3) ∧
      (y ∈ P3 → y ∉ P0 ∧ y ∉ P1 ∧ y ∉ P2) := by
    intro y
    simp only [P0, P1, P2, P3, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hgf : Function.LeftInverse g f := by
    intro x
    by_cases h0 : x ∈ Q0
    · have hf : f x = (e0 ⟨x, h0⟩).1 := by simp only [f, h0, ↓reduceDIte]
      have hp0 : (e0 ⟨x, h0⟩).1 ∈ P0 := (e0 ⟨x, h0⟩).2
      rw [hf]
      simp only [g, hp0, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
    · by_cases h1 : x ∈ Q1
      · have hf : f x = (e1 ⟨x, h1⟩).1 := by simp only [f, h0, h1, ↓reduceDIte]
        have hp1 : (e1 ⟨x, h1⟩).1 ∈ P1 := (e1 ⟨x, h1⟩).2
        have hp0 : (e1 ⟨x, h1⟩).1 ∉ P0 := ((hP_disj _).2.1 hp1).1
        rw [hf]
        simp only [g, hp0, hp1, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      · by_cases h2 : x ∈ Q2
        · have hf : f x = (e2 ⟨x, h2⟩).1 := by simp only [f, h0, h1, h2, ↓reduceDIte]
          have hp2 : (e2 ⟨x, h2⟩).1 ∈ P2 := (e2 ⟨x, h2⟩).2
          have hp0 : (e2 ⟨x, h2⟩).1 ∉ P0 := ((hP_disj _).2.2.1 hp2).1
          have hp1 : (e2 ⟨x, h2⟩).1 ∉ P1 := ((hP_disj _).2.2.1 hp2).2.1
          rw [hf]
          simp only [g, hp0, hp1, hp2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        · by_cases h3 : x ∈ Q3
          · have hf : f x = (e3 ⟨x, h3⟩).1 := by simp only [f, h0, h1, h2, h3, ↓reduceDIte]
            have hp3 : (e3 ⟨x, h3⟩).1 ∈ P3 := (e3 ⟨x, h3⟩).2
            have hp0 : (e3 ⟨x, h3⟩).1 ∉ P0 := ((hP_disj _).2.2.2 hp3).1
            have hp1 : (e3 ⟨x, h3⟩).1 ∉ P1 := ((hP_disj _).2.2.2 hp3).2.1
            have hp2 : (e3 ⟨x, h3⟩).1 ∉ P2 := ((hP_disj _).2.2.2 hp3).2.2
            rw [hf]
            simp only [g, hp0, hp1, hp2, hp3, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
          · have hxR : x ∉ R := by
              intro hxR
              by_cases hA : x ∈ A2
              · by_cases hB : x ∈ B2
                · exact h0 (Finset.mem_inter.mpr ⟨hA, hB⟩)
                · exact h1 (Finset.mem_sdiff.mpr ⟨hA, hB⟩)
              · by_cases hB : x ∈ B2
                · exact h2 (Finset.mem_sdiff.mpr ⟨hB, hA⟩)
                · exact h3 (Finset.mem_sdiff.mpr ⟨hxR, by simp [hA, hB]⟩)
            have hf : f x = x := by simp only [f, h0, h1, h2, h3, ↓reduceDIte]
            have hp0 : x ∉ P0 := fun h => hxR (hP0_sub h)
            have hp1 : x ∉ P1 := fun h => hxR (hP1_sub h)
            have hp2 : x ∉ P2 := fun h => hxR (hP2_sub h)
            have hp3 : x ∉ P3 := fun h => hxR (hP3_sub h)
            rw [hf]
            simp only [g, hp0, hp1, hp2, hp3, ↓reduceDIte]
  refine ⟨f, hgf.injective, ?_, ?_, ?_⟩
  · intro x hxR
    by_cases h0 : x ∈ Q0
    · simp only [f, h0, ↓reduceDIte]; exact hP0_sub (e0 ⟨x, h0⟩).2
    · by_cases h1 : x ∈ Q1
      · simp only [f, h0, h1, ↓reduceDIte]; exact hP1_sub (e1 ⟨x, h1⟩).2
      · by_cases h2 : x ∈ Q2
        · simp only [f, h0, h1, h2, ↓reduceDIte]; exact hP2_sub (e2 ⟨x, h2⟩).2
        · by_cases h3 : x ∈ Q3
          · simp only [f, h0, h1, h2, h3, ↓reduceDIte]; exact hP3_sub (e3 ⟨x, h3⟩).2
          · simp only [f, h0, h1, h2, h3, ↓reduceDIte]; exact hxR
  · ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hxA2, rfl⟩
      by_cases hxB2 : x ∈ B2
      · have h0 : x ∈ Q0 := Finset.mem_inter.mpr ⟨hxA2, hxB2⟩
        simp only [f, h0, ↓reduceDIte]
        exact (Finset.mem_inter.mp (e0 ⟨x, h0⟩).2).1
      · have h0 : x ∉ Q0 := fun h => hxB2 (Finset.mem_inter.mp h).2
        have h1 : x ∈ Q1 := Finset.mem_sdiff.mpr ⟨hxA2, hxB2⟩
        simp only [f, h0, h1, ↓reduceDIte]
        exact (Finset.mem_sdiff.mp (e1 ⟨x, h1⟩).2).1
    · intro hyA1
      by_cases hyB1 : y ∈ B1
      · have hp0 : y ∈ P0 := Finset.mem_inter.mpr ⟨hyA1, hyB1⟩
        let x := e0.symm ⟨y, hp0⟩
        refine ⟨x.1, (Finset.mem_inter.mp x.2).1, ?_⟩
        have h0 : x.1 ∈ Q0 := x.2
        simp only [f, h0, ↓reduceDIte, Subtype.coe_eta, x, Equiv.apply_symm_apply]
      · have hp1 : y ∈ P1 := Finset.mem_sdiff.mpr ⟨hyA1, hyB1⟩
        let x := e1.symm ⟨y, hp1⟩
        refine ⟨x.1, (Finset.mem_sdiff.mp x.2).1, ?_⟩
        have h1 : x.1 ∈ Q1 := x.2
        have h0 : x.1 ∉ Q0 := ((hQ_disj _).2.1 h1).1
        simp only [f, h0, h1, ↓reduceDIte, Subtype.coe_eta, x, Equiv.apply_symm_apply]
  · ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hxB2, rfl⟩
      by_cases hxA2 : x ∈ A2
      · have h0 : x ∈ Q0 := Finset.mem_inter.mpr ⟨hxA2, hxB2⟩
        simp only [f, h0, ↓reduceDIte]
        exact (Finset.mem_inter.mp (e0 ⟨x, h0⟩).2).2
      · have h0 : x ∉ Q0 := fun h => hxA2 (Finset.mem_inter.mp h).1
        have h1 : x ∉ Q1 := fun h => hxA2 (Finset.mem_sdiff.mp h).1
        have h2 : x ∈ Q2 := Finset.mem_sdiff.mpr ⟨hxB2, hxA2⟩
        simp only [f, h0, h1, h2, ↓reduceDIte]
        exact (Finset.mem_sdiff.mp (e2 ⟨x, h2⟩).2).1
    · intro hyB1
      by_cases hyA1 : y ∈ A1
      · have hp0 : y ∈ P0 := Finset.mem_inter.mpr ⟨hyA1, hyB1⟩
        let x := e0.symm ⟨y, hp0⟩
        refine ⟨x.1, (Finset.mem_inter.mp x.2).2, ?_⟩
        have h0 : x.1 ∈ Q0 := x.2
        simp only [f, h0, ↓reduceDIte, Subtype.coe_eta, x, Equiv.apply_symm_apply]
      · have hp2 : y ∈ P2 := Finset.mem_sdiff.mpr ⟨hyB1, hyA1⟩
        let x := e2.symm ⟨y, hp2⟩
        refine ⟨x.1, (Finset.mem_sdiff.mp x.2).1, ?_⟩
        have h2 : x.1 ∈ Q2 := x.2
        have h0 : x.1 ∉ Q0 := ((hQ_disj _).2.2.1 h2).1
        have h1 : x.1 ∉ Q1 := ((hQ_disj _).2.2.1 h2).2.1
        simp only [f, h0, h1, h2, ↓reduceDIte, Subtype.coe_eta, x, Equiv.apply_symm_apply]

private lemma path_odd_even_bound (m : ℕ) (a d : ℕ → ℕ) :
    ∀ k : ℕ,
      (∀ i < k, a i ≤ m ∧ a (i + 1) ≤ m ∧ Nat.dist (a i) (a (i + 1)) ≤ d i ∧
        d i ≤ a i + a (i + 1) ∧ d i + a i + a (i + 1) ≤ 2 * m) →
      ∀ H : Finset ℕ, H ⊆ Finset.range k →
        (Even H.card →
          (∑ i ∈ H, d i) + (∑ i ∈ Finset.range k \ H, (m - d i)) + Nat.dist (a 0) (a k) ≤ k * m) ∧
        (Odd H.card →
          (∑ i ∈ H, d i) + (∑ i ∈ Finset.range k \ H, (m - d i)) + Nat.dist (a 0 + a k) m ≤ k * m) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _ H hH
    have hHe : H = ∅ := Finset.subset_empty.mp (by simpa using hH)
    subst hHe
    refine ⟨?_, ?_⟩
    · intro _; simp [Nat.dist]
    · intro hodd; simp at hodd
  | succ k ih =>
    intro hstep H hH
    have hstep_prev : ∀ i < k, a i ≤ m ∧ a (i + 1) ≤ m ∧ Nat.dist (a i) (a (i + 1)) ≤ d i ∧
        d i ≤ a i + a (i + 1) ∧ d i + a i + a (i + 1) ≤ 2 * m :=
      fun i hi => hstep i (Nat.lt_succ_of_lt hi)
    have hk_step := hstep k (Nat.lt_succ_self k)
    have hdk_le : d k ≤ m := pair_dist_le_m hk_step.2.2.2.1 hk_step.2.2.2.2
    let H' := H ∩ Finset.range k
    have hH'_sub : H' ⊆ Finset.range k := Finset.inter_subset_right
    have hIH := ih hstep_prev H' hH'_sub
    have hk_not_H' : k ∉ H' := fun h => (Finset.mem_range.mp (Finset.mem_inter.mp h).2).false
    by_cases hkH : k ∈ H
    · have hH_eq : H = insert k H' := by
        ext x
        simp only [H', Finset.mem_insert, Finset.mem_inter, Finset.mem_range]
        constructor
        · intro hx
          have hxlt : x < k + 1 := Finset.mem_range.mp (hH hx)
          rcases Nat.lt_succ_iff_lt_or_eq.mp hxlt with hlt | rfl
          · exact Or.inr ⟨hx, hlt⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨hx, _⟩)
          · exact hkH
          · exact hx
      have hsdiff_eq : Finset.range (k + 1) \ H = Finset.range k \ H' := by
        ext x
        simp only [H', Finset.mem_sdiff, Finset.mem_range, Finset.mem_inter]
        constructor
        · rintro ⟨hxlt, hxn⟩
          refine ⟨?_, fun h => hxn h.1⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hxlt with hlt | rfl
          · exact hlt
          · exact absurd hkH hxn
        · rintro ⟨hxlt, hxn⟩
          exact ⟨Nat.lt_succ_of_lt hxlt, fun hxH => hxn ⟨hxH, hxlt⟩⟩
      have hcard_eq : H.card = H'.card + 1 := by
        rw [hH_eq, Finset.card_insert_of_notMem hk_not_H']
      have hsumH : ∑ i ∈ H, d i = d k + ∑ i ∈ H', d i := by
        rw [hH_eq, Finset.sum_insert hk_not_H']
      have hsumC : ∑ i ∈ Finset.range (k + 1) \ H, (m - d i) =
          ∑ i ∈ Finset.range k \ H', (m - d i) := by
        rw [hsdiff_eq]
      refine ⟨?_, ?_⟩
      · intro hev
        have hodd' : Odd H'.card := by
          obtain ⟨t, ht⟩ := hev
          exact ⟨t - 1, by omega⟩
        have hbound := hIH.2 hodd'
        rw [hsumH, hsumC]
        unfold Nat.dist at hbound hk_step ⊢
        have : (k + 1) * m = k * m + m := by ring
        omega
      · intro hodd
        have hev' : Even H'.card := by
          obtain ⟨t, ht⟩ := hodd
          exact ⟨t, by omega⟩
        have hbound := hIH.1 hev'
        rw [hsumH, hsumC]
        unfold Nat.dist at hbound hk_step ⊢
        have : (k + 1) * m = k * m + m := by ring
        omega
    · have hH_eq : H = H' := by
        ext x
        simp only [H', Finset.mem_inter, Finset.mem_range]
        constructor
        · intro hx
          have hxlt : x < k + 1 := Finset.mem_range.mp (hH hx)
          refine ⟨hx, ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hxlt with hlt | rfl
          · exact hlt
          · exact absurd hx hkH
        · exact fun h => h.1
      have hsdiff_eq : Finset.range (k + 1) \ H = insert k (Finset.range k \ H') := by
        ext x
        simp only [H', Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, Finset.mem_inter]
        constructor
        · rintro ⟨hxlt, hxn⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hxlt with hlt | rfl
          · exact Or.inr ⟨hlt, fun h => hxn h.1⟩
          · exact Or.inl rfl
        · rintro (heq | ⟨hxlt, hxn⟩)
          · rw [heq]; exact ⟨Nat.lt_succ_self k, hkH⟩
          · exact ⟨Nat.lt_succ_of_lt hxlt, fun hxH => hxn ⟨hxH, hxlt⟩⟩
      have hk_not_C : k ∉ Finset.range k \ H' := by simp
      have hsumC : ∑ i ∈ Finset.range (k + 1) \ H, (m - d i) =
          (m - d k) + ∑ i ∈ Finset.range k \ H', (m - d i) := by
        rw [hsdiff_eq, Finset.sum_insert hk_not_C]
      rw [hH_eq] at *
      refine ⟨?_, ?_⟩
      · intro hev
        have hbound := hIH.1 hev
        rw [hsumC]
        unfold Nat.dist at hbound hk_step ⊢
        have : (k + 1) * m = k * m + m := by ring
        omega
      · intro hodd
        have hbound := hIH.2 hodd
        rw [hsumC]
        unfold Nat.dist at hbound hk_step ⊢
        have : (k + 1) * m = k * m + m := by ring
        omega

private lemma path_parity (a d : ℕ → ℕ) :
    ∀ k : ℕ, (∀ i < k, Even (a i + a (i + 1) + d i)) →
      Even (a 0 + a k + ∑ i ∈ Finset.range k, d i) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨a 0, by simp⟩
  | succ k ih =>
    intro h
    obtain ⟨t1, ht1⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨t2, ht2⟩ := h k (Nat.lt_succ_self k)
    rw [Finset.sum_range_succ]
    refine ⟨t1 + t2 - a k, ?_⟩
    omega

private lemma exists_chord_dist {k m : ℕ} {a d : ℕ → ℕ} (hk : 3 ≤ k)
    (hpair : ∀ i ∈ Finset.range (k + 1), a i ≤ m ∧ Nat.dist (a i) (a ((i + 1) % (k + 1))) ≤ d i ∧
      d i ≤ a i + a ((i + 1) % (k + 1)) ∧ d i + a i + a ((i + 1) % (k + 1)) ≤ 2 * m ∧
      Even (a i + a ((i + 1) % (k + 1)) + d i))
    (hcut : ∀ H : Finset ℕ, H ⊆ Finset.range (k + 1) → Odd H.card →
      (∑ i ∈ H, d i) + (∑ i ∈ Finset.range (k + 1) \ H, (m - d i)) ≤ k * m) :
    ∃ x : ℕ,
      Nat.dist (a (k - 1)) (a 0) ≤ x ∧
      x ≤ a (k - 1) + a 0 ∧
      x + a (k - 1) + a 0 ≤ 2 * m ∧
      Even (a (k - 1) + a 0 + x) ∧
      (d (k - 1) ≤ d k + x ∧ d k ≤ x + d (k - 1) ∧ x ≤ d (k - 1) + d k ∧
        d (k - 1) + d k + x ≤ 2 * m) ∧
      (∀ H : Finset ℕ, H ⊆ Finset.range (k - 1) → Odd H.card →
        (∑ i ∈ H, d i) + (∑ i ∈ Finset.range (k - 1) \ H, (m - d i)) + (m - x) ≤ (k - 1) * m) ∧
      (∀ H : Finset ℕ, H ⊆ Finset.range (k - 1) → Even H.card →
        (∑ i ∈ H, d i) + (∑ i ∈ Finset.range (k - 1) \ H, (m - d i)) + x ≤ (k - 1) * m) := by
  classical
  let E1 := Finset.range (k - 1)
  have hd_le_m : ∀ i ∈ Finset.range (k + 1), d i ≤ m := fun i hi =>
    pair_dist_le_m (hpair i hi).2.2.1 (hpair i hi).2.2.2.1
  have hpair_lt : ∀ i < k - 1, a i ≤ m ∧ a (i + 1) ≤ m ∧ Nat.dist (a i) (a (i + 1)) ≤ d i ∧
      d i ≤ a i + a (i + 1) ∧ d i + a i + a (i + 1) ≤ 2 * m ∧ Even (a i + a (i + 1) + d i) := by
    intro i hi
    have hp := hpair i (Finset.mem_range.mpr (by omega))
    have hp1 := hpair (i + 1) (Finset.mem_range.mpr (by omega))
    have hmod : (i + 1) % (k + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hp
    exact ⟨hp.1, hp1.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
  have hpk1 := hpair (k - 1) (Finset.mem_range.mpr (by omega))
  have hmod_k1 : (k - 1 + 1) % (k + 1) = k := by
    have : k - 1 + 1 = k := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  rw [hmod_k1] at hpk1
  have hpk := hpair k (Finset.mem_range.mpr (by omega))
  have hmod_k : (k + 1) % (k + 1) = 0 := Nat.mod_self (k + 1)
  rw [hmod_k] at hpk
  have hp0 := hpair 0 (Finset.mem_range.mpr (by omega))
  have hdk1_le : d (k - 1) ≤ m := hd_le_m (k - 1) (Finset.mem_range.mpr (by omega))
  have hdk_le : d k ≤ m := hd_le_m k (Finset.mem_range.mpr (by omega))
  -- Natural-number and integer fE1
  let fN : Finset ℕ → ℕ := fun H => (∑ i ∈ H, d i) + ∑ i ∈ E1 \ H, (m - d i)
  let fZ : Finset ℕ → ℤ := fun H => (fN H : ℤ)
  have hfZ_eq : ∀ H : Finset ℕ, H ⊆ E1 →
      fZ H = (∑ i ∈ H, (d i : ℤ)) + ∑ i ∈ E1 \ H, ((m : ℤ) - d i) := by
    intro H hH
    simp only [fZ, fN, Nat.cast_add, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi_lt : i < k + 1 := by
      have := Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
      omega
    exact Nat.cast_sub (hd_le_m i (Finset.mem_range.mpr hi_lt))
  -- Build lower-bound set in ℤ
  let L0 : ℤ := (Nat.dist (a (k - 1)) (a 0) : ℤ)
  let L2a : ℤ := (d (k - 1) : ℤ) - d k
  let L2b : ℤ := (d k : ℤ) - d (k - 1)
  let Lbase : Finset ℤ := {L0, L2a, L2b}
  let Lodd : Finset ℤ :=
    (E1.powerset.filter (fun H => Odd H.card)).image (fun H => fZ H - ((k - 2 : ℕ) : ℤ) * m)
  let Lset : Finset ℤ := Lbase ∪ Lodd
  have hL0_mem : L0 ∈ Lset := Finset.mem_union_left _ (by simp [Lbase])
  have hL2a_mem : L2a ∈ Lset := Finset.mem_union_left _ (by simp [Lbase])
  have hL2b_mem : L2b ∈ Lset := Finset.mem_union_left _ (by simp [Lbase])
  have hL_ne : Lset.Nonempty := ⟨L0, hL0_mem⟩
  let xZ : ℤ := Lset.max' hL_ne
  have hxZ_ge_L0 : L0 ≤ xZ := Finset.le_max' Lset L0 hL0_mem
  have hxZ_nonneg : 0 ≤ xZ := le_trans (Nat.cast_nonneg _) hxZ_ge_L0
  let x : ℕ := xZ.toNat
  have hx_cast : (x : ℤ) = xZ := Int.toNat_of_nonneg hxZ_nonneg
  -- Parity of every element of Lset
  have hpar_path := path_parity a d (k - 1) (fun i hi => (hpair_lt i hi).2.2.2.2.2)
  have hpar_Lset : ∀ y ∈ Lset, 2 ∣ (a (k - 1) : ℤ) + a 0 + y := by
    intro y hy
    rcases Finset.mem_union.mp hy with hbase | hodd
    · simp only [Lbase, Finset.mem_insert, Finset.mem_singleton] at hbase
      rcases hbase with rfl | rfl | rfl
      · simp only [L0, Nat.dist]
        omega
      · obtain ⟨t1, ht1⟩ := hpk1.2.2.2.2
        obtain ⟨t2, ht2⟩ := hpk.2.2.2.2
        simp only [L2a]
        omega
      · obtain ⟨t1, ht1⟩ := hpk1.2.2.2.2
        obtain ⟨t2, ht2⟩ := hpk.2.2.2.2
        simp only [L2b]
        omega
    · rcases Finset.mem_image.mp hodd with ⟨H, hH, rfl⟩
      have hHE1 : H ⊆ E1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hH).1
      have hHodd : Odd H.card := (Finset.mem_filter.mp hH).2
      rw [hfZ_eq H hHE1]
      have hsplit : (∑ i ∈ E1, (d i : ℤ)) =
          (∑ i ∈ H, (d i : ℤ)) + ∑ i ∈ E1 \ H, (d i : ℤ) := by
        rw [add_comm, Finset.sum_sdiff hHE1]
      have hsub_sum :
          (∑ i ∈ E1 \ H, ((m : ℤ) - d i)) =
          ((E1 \ H).card : ℤ) * m - ∑ i ∈ E1 \ H, (d i : ℤ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcard_diff : H.card + (E1 \ H).card = k - 1 := by
        have h1 := Finset.card_sdiff_add_card_eq_card hHE1
        have h2 : E1.card = k - 1 := Finset.card_range (k - 1)
        omega
      obtain ⟨t0, ht0⟩ := hpar_path
      obtain ⟨t1, ht1⟩ := hHodd
      have hsum_cast : (∑ i ∈ E1, (d i : ℤ)) = ((∑ i ∈ Finset.range (k - 1), d i : ℕ) : ℤ) := by
        simp [E1]
      rw [hsub_sum]
      have hpar_eq :
          (a (k - 1) : ℤ) + a 0 +
            ((∑ i ∈ H, (d i : ℤ)) + (((E1 \ H).card : ℤ) * m - ∑ i ∈ E1 \ H, (d i : ℤ)) -
              ((k - 2 : ℕ) : ℤ) * m) =
          ((a 0 : ℤ) + a (k - 1) + ∑ i ∈ E1, (d i : ℤ)) -
            2 * (∑ i ∈ E1 \ H, (d i : ℤ)) +
            (((E1 \ H).card : ℤ) - ((k - 2 : ℕ) : ℤ)) * m := by
        linarith [hsplit]
      rw [hpar_eq]
      have hcard_even : 2 ∣ (((E1 \ H).card : ℤ) - ((k - 2 : ℕ) : ℤ)) := by omega
      obtain ⟨q, hq⟩ := hcard_even
      refine ⟨(t0 : ℤ) - (∑ i ∈ E1 \ H, (d i : ℤ)) + q * m, ?_⟩
      have ht0' : (a 0 : ℤ) + a (k - 1) + ((∑ i ∈ Finset.range (k - 1), d i : ℕ) : ℤ) =
          2 * (t0 : ℤ) := by omega
      rw [hq, hsum_cast]
      linarith [ht0']
  -- Helper: relate fN H with full-cycle cut on H ∪ S2 for S2 ⊆ {k-1, k}
  have hcut_split : ∀ H1 : Finset ℕ, H1 ⊆ E1 →
      ∀ (b1 b2 : Bool),
        Odd (H1.card + (if b1 then 1 else 0) + (if b2 then 1 else 0)) →
        fN H1 + (if b1 then d (k - 1) else m - d (k - 1)) +
          (if b2 then d k else m - d k) ≤ k * m := by
    intro H1 hH1 b1 b2 hodd
    let H2 : Finset ℕ := (if b1 then {k - 1} else ∅) ∪ (if b2 then {k} else ∅)
    let H : Finset ℕ := H1 ∪ H2
    have hdisj12 : Disjoint H1 H2 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have hilt : i < k - 1 := Finset.mem_range.mp (hH1 hi1)
      have hi2' : i = k - 1 ∨ i = k := by
        simp only [H2, Finset.mem_union] at hi2
        rcases hi2 with h | h
        · cases b1 <;> simp at h; left; exact h
        · cases b2 <;> simp at h; right; exact h
      omega
    have hHsub : H ⊆ Finset.range (k + 1) := by
      intro i hi
      rcases Finset.mem_union.mp hi with hi1 | hi2
      · exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (hH1 hi1); omega)
      · simp only [H2, Finset.mem_union] at hi2
        rcases hi2 with h | h
        · cases b1 <;> simp at h; subst h; exact Finset.mem_range.mpr (by omega)
        · cases b2 <;> simp at h; subst h; exact Finset.mem_range.mpr (by omega)
    have hcardH2 : H2.card = (if b1 then 1 else 0) + (if b2 then 1 else 0) := by
      cases b1 <;> cases b2 <;> simp [H2]
      rw [Finset.card_pair (by omega)]
    have hcardH : H.card = H1.card + (if b1 then 1 else 0) + (if b2 then 1 else 0) := by
      rw [Finset.card_union_of_disjoint hdisj12, hcardH2, add_assoc]
    have hHodd' : Odd H.card := by rw [hcardH]; exact hodd
    have hmain := hcut H hHsub hHodd'
    have hsumH : ∑ i ∈ H, d i = (∑ i ∈ H1, d i) +
        (if b1 then d (k - 1) else 0) + (if b2 then d k else 0) := by
      rw [Finset.sum_union hdisj12]
      have hsumH2 : ∑ i ∈ H2, d i = (if b1 then d (k - 1) else 0) + (if b2 then d k else 0) := by
        cases b1 <;> cases b2 <;> simp [H2]
        rw [Finset.sum_pair (by omega)]
      rw [hsumH2, add_assoc]
    have hcomp_eq : Finset.range (k + 1) \ H =
        (E1 \ H1) ∪ ((if b1 then ∅ else {k - 1}) ∪ (if b2 then ∅ else {k})) := by
      have hH1_lt : ∀ x ∈ H1, x < k - 1 := fun x hx => Finset.mem_range.mp (hH1 hx)
      ext i
      simp only [H, H2, E1, Finset.mem_sdiff, Finset.mem_range, Finset.mem_union]
      cases b1 <;> cases b2 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton, Finset.notMem_empty,
          false_or, or_false] <;>
        (by_cases hi1 : i ∈ H1
         · have hlt := hH1_lt i hi1
           have hne1 : i ≠ k - 1 := by omega
           have hne2 : i ≠ k := by omega
           simp [hi1, hne1, hne2]
         · simp only [hi1, false_or, not_false_eq_true, and_true]
           constructor <;> intro h <;> omega)
    have hcomp_disj : Disjoint (E1 \ H1)
        ((if b1 then ∅ else {k - 1}) ∪ (if b2 then ∅ else {k})) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have hilt : i < k - 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hi1).1
      cases b1 <;> cases b2 <;> simp at hi2 <;> omega
    have hsumC : ∑ i ∈ Finset.range (k + 1) \ H, (m - d i) =
        (∑ i ∈ E1 \ H1, (m - d i)) +
        (if b1 then 0 else m - d (k - 1)) + (if b2 then 0 else m - d k) := by
      rw [hcomp_eq, Finset.sum_union hcomp_disj]
      have hsumC2 :
          ∑ i ∈ ((if b1 then ∅ else {k - 1}) ∪ (if b2 then ∅ else {k})), (m - d i) =
          (if b1 then 0 else m - d (k - 1)) + (if b2 then 0 else m - d k) := by
        cases b1 <;> cases b2 <;> simp
        rw [Finset.sum_pair (by omega)]
      rw [hsumC2, add_assoc]
    rw [hsumH, hsumC] at hmain
    dsimp only [fN]
    cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmain ⊢ <;> omega
  -- Path bound on E1
  have hpath := path_odd_even_bound m a d (k - 1) (fun i hi =>
    ⟨(hpair_lt i hi).1, (hpair_lt i hi).2.1, (hpair_lt i hi).2.2.1,
      (hpair_lt i hi).2.2.2.1, (hpair_lt i hi).2.2.2.2.1⟩)
  -- Helper: L1 ≤ U1 (two subsets of E1 of opposite parity)
  have hL1_le_U1 : ∀ H1 H2 : Finset ℕ, H1 ⊆ E1 → H2 ⊆ E1 →
      Odd H1.card → Even H2.card → fN H1 + fN H2 ≤ (2 * (k - 1) - 1) * m := by
    intro H1 H2 hH1 hH2 hodd hev
    have hne : H1 ≠ H2 := by
      intro heq
      rw [heq] at hodd
      obtain ⟨t1, ht1⟩ := hodd
      obtain ⟨t2, ht2⟩ := hev
      omega
    have hex : ∃ i0 ∈ E1, (i0 ∈ H1 ∧ i0 ∉ H2) ∨ (i0 ∉ H1 ∧ i0 ∈ H2) := by
      by_contra hall
      push Not at hall
      apply hne
      ext i
      constructor
      · intro hi1
        have hiE := hH1 hi1
        exact (hall i hiE).1 hi1
      · intro hi2
        have hiE := hH2 hi2
        by_contra hi1
        exact (hall i hiE).2 hi1 hi2
    obtain ⟨i0, hi0E, hi0diff⟩ := hex
    let g1 : ℕ → ℕ := fun i => if i ∈ H1 then d i else m - d i
    let g2 : ℕ → ℕ := fun i => if i ∈ H2 then d i else m - d i
    have hf1 : fN H1 = ∑ i ∈ E1, g1 i := by
      dsimp only [fN, g1]
      conv_rhs => rw [← Finset.sum_sdiff hH1, add_comm]
      congr 1
      · refine Finset.sum_congr rfl (fun i hi => by simp [hi])
      · refine Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_sdiff.mp hi).2])
    have hf2 : fN H2 = ∑ i ∈ E1, g2 i := by
      dsimp only [fN, g2]
      conv_rhs => rw [← Finset.sum_sdiff hH2, add_comm]
      congr 1
      · refine Finset.sum_congr rfl (fun i hi => by simp [hi])
      · refine Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_sdiff.mp hi).2])
    rw [hf1, hf2, ← Finset.sum_add_distrib]
    rw [← Finset.add_sum_erase E1 (fun i => g1 i + g2 i) hi0E]
    have hi0_le : g1 i0 + g2 i0 = m := by
      have hdi0 : d i0 ≤ m := hd_le_m i0 (Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hi0E; omega))
      rcases hi0diff with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [g1, g2, h1, h2, ↓reduceIte] <;> omega
    have hrest : ∑ i ∈ E1.erase i0, (g1 i + g2 i) ≤ (k - 2) * (2 * m) := by
      calc
        ∑ i ∈ E1.erase i0, (g1 i + g2 i) ≤ ∑ _i ∈ E1.erase i0, (2 * m) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          have hiE := (Finset.mem_erase.mp hi).2
          have hdi : d i ≤ m := hd_le_m i (Finset.mem_range.mpr (by
            have := Finset.mem_range.mp hiE; omega))
          simp only [g1, g2]
          split_ifs <;> omega
        _ = (E1.erase i0).card * (2 * m) := by rw [Finset.sum_const, smul_eq_mul]
        _ = (k - 2) * (2 * m) := by
          rw [Finset.card_erase_of_mem hi0E]
          simp only [E1, Finset.card_range]
          have : k - 1 - 1 = k - 2 := by omega
          rw [this]
    have hmul : m + (k - 2) * (2 * m) = (2 * (k - 1) - 1) * m := by
      have : 1 + (k - 2) * 2 = 2 * (k - 1) - 1 := by omega
      calc
        m + (k - 2) * (2 * m) = (1 + (k - 2) * 2) * m := by ring
        _ = (2 * (k - 1) - 1) * m := by rw [this]
    omega
  -- Check all upper bounds against Lset
  have hx_le_U0a : xZ ≤ (a (k - 1) : ℤ) + a 0 := by
    refine Finset.max'_le Lset hL_ne _ ?_
    intro y hy
    rcases Finset.mem_union.mp hy with hbase | hodd
    · simp only [Lbase, Finset.mem_insert, Finset.mem_singleton] at hbase
      rcases hbase with rfl | rfl | rfl
      · simp only [L0, Nat.dist]; omega
      · have h1 := hpk1.2.2.1; have h2 := hpk.2.1; unfold Nat.dist at h2; simp only [L2a]; omega
      · have h1 := hpk.2.2.1; have h2 := hpk1.2.1; unfold Nat.dist at h2; simp only [L2b]; omega
    · rcases Finset.mem_image.mp hodd with ⟨H, hH, rfl⟩
      have hHE1 : H ⊆ E1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hH).1
      have hHodd : Odd H.card := (Finset.mem_filter.mp hH).2
      have hb := (hpath H hHE1).2 hHodd
      unfold Nat.dist at hb
      dsimp only [fZ, fN, E1]
      have : ((k - 1 : ℕ) : ℤ) * m = ((k - 2 : ℕ) : ℤ) * m + m := by
        have h1 : (k - 1 : ℕ) = (k - 2) + 1 := by omega
        rw [h1]; push_cast; ring
      omega
  have hx_le_U0b : xZ ≤ 2 * (m : ℤ) - a (k - 1) - a 0 := by
    refine Finset.max'_le Lset hL_ne _ ?_
    intro y hy
    rcases Finset.mem_union.mp hy with hbase | hodd
    · simp only [Lbase, Finset.mem_insert, Finset.mem_singleton] at hbase
      rcases hbase with rfl | rfl | rfl
      · have h1 := hpk1.1; have h2 := hp0.1; simp only [L0, Nat.dist]; omega
      · have h1 := hpk1.2.2.2.1; have h2 := hpk.2.1; unfold Nat.dist at h2; simp only [L2a]; omega
      · have h1 := hpk.2.2.2.1; have h2 := hpk1.2.1; unfold Nat.dist at h2; simp only [L2b]; omega
    · rcases Finset.mem_image.mp hodd with ⟨H, hH, rfl⟩
      have hHE1 : H ⊆ E1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hH).1
      have hHodd : Odd H.card := (Finset.mem_filter.mp hH).2
      have hb := (hpath H hHE1).2 hHodd
      unfold Nat.dist at hb
      dsimp only [fZ, fN, E1]
      have : ((k - 1 : ℕ) : ℤ) * m = ((k - 2 : ℕ) : ℤ) * m + m := by
        have h1 : (k - 1 : ℕ) = (k - 2) + 1 := by omega
        rw [h1]; push_cast; ring
      omega
  have hx_le_U2a : xZ ≤ (d (k - 1) : ℤ) + d k := by
    refine Finset.max'_le Lset hL_ne _ ?_
    intro y hy
    rcases Finset.mem_union.mp hy with hbase | hodd
    · simp only [Lbase, Finset.mem_insert, Finset.mem_singleton] at hbase
      rcases hbase with rfl | rfl | rfl
      · have h1 := hpk1.2.1; have h2 := hpk.2.1; unfold Nat.dist at h1 h2; simp only [L0, Nat.dist]; omega
      · simp only [L2a]; omega
      · simp only [L2b]; omega
    · rcases Finset.mem_image.mp hodd with ⟨H, hH, rfl⟩
      have hHE1 : H ⊆ E1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hH).1
      have hHodd : Odd H.card := (Finset.mem_filter.mp hH).2
      have hc := hcut_split H hHE1 false false (by simpa using hHodd)
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      dsimp only [fZ]
      have : (k : ℤ) * m = ((k - 2 : ℕ) : ℤ) * m + 2 * m := by
        have h1 : k = (k - 2) + 2 := by omega
        conv_lhs => rw [h1]
        push_cast; ring
      omega
  have hx_le_U2b : xZ ≤ 2 * (m : ℤ) - d (k - 1) - d k := by
    refine Finset.max'_le Lset hL_ne _ ?_
    intro y hy
    rcases Finset.mem_union.mp hy with hbase | hodd
    · simp only [Lbase, Finset.mem_insert, Finset.mem_singleton] at hbase
      rcases hbase with rfl | rfl | rfl
      · have h1 := hpk1.2.2.1; have h2 := hpk1.2.2.2.1
        have h3 := hpk.2.2.1; have h4 := hpk.2.2.2.1
        simp only [L0, Nat.dist]; omega
      · simp only [L2a]; omega
      · simp only [L2b]; omega
    · rcases Finset.mem_image.mp hodd with ⟨H, hH, rfl⟩
      have hHE1 : H ⊆ E1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hH).1
      have hHodd : Odd H.card := (Finset.mem_filter.mp hH).2
      have hodd2 : Odd (H.card + 1 + 1) := by
        obtain ⟨t, ht⟩ := hHodd; exact ⟨t + 1, by omega⟩
      have hc := hcut_split H hHE1 true true (by simpa using hodd2)
      simp only [↓reduceIte] at hc
      dsimp only [fZ]
      have : (k : ℤ) * m = ((k - 2 : ℕ) : ℤ) * m + 2 * m := by
        have h1 : k = (k - 2) + 2 := by omega
        conv_lhs => rw [h1]
        push_cast; ring
      omega
  have hx_le_U1 : ∀ H : Finset ℕ, H ⊆ E1 → Even H.card →
      xZ ≤ ((k - 1 : ℕ) : ℤ) * m - fZ H := by
    intro H hHE1 hHev
    refine Finset.max'_le Lset hL_ne _ ?_
    intro y hy
    rcases Finset.mem_union.mp hy with hbase | hodd
    · simp only [Lbase, Finset.mem_insert, Finset.mem_singleton] at hbase
      rcases hbase with rfl | rfl | rfl
      · have hb := (hpath H hHE1).1 hHev
        dsimp only [L0, fZ, fN, E1]
        have hcomm : Nat.dist (a (k - 1)) (a 0) = Nat.dist (a 0) (a (k - 1)) := Nat.dist_comm _ _
        rw [hcomm]
        omega
      · have hodd' : Odd (H.card + 1 + 0) := by
          obtain ⟨t, ht⟩ := hHev; exact ⟨t, by omega⟩
        have hc := hcut_split H hHE1 true false (by simpa using hodd')
        simp only [↓reduceIte, Bool.false_eq_true] at hc
        dsimp only [L2a, fZ]
        have : (k : ℤ) * m = ((k - 1 : ℕ) : ℤ) * m + m := by
          have h1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [h1]
          push_cast; ring
        omega
      · have hodd' : Odd (H.card + 0 + 1) := by
          obtain ⟨t, ht⟩ := hHev; exact ⟨t, by omega⟩
        have hc := hcut_split H hHE1 false true (by simpa using hodd')
        simp only [↓reduceIte, Bool.false_eq_true] at hc
        dsimp only [L2b, fZ]
        have : (k : ℤ) * m = ((k - 1 : ℕ) : ℤ) * m + m := by
          have h1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [h1]
          push_cast; ring
        omega
    · rcases Finset.mem_image.mp hodd with ⟨H1, hH1, rfl⟩
      have hH1E : H1 ⊆ E1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hH1).1
      have hH1odd : Odd H1.card := (Finset.mem_filter.mp hH1).2
      have hle := hL1_le_U1 H1 H hH1E hHE1 hH1odd hHev
      dsimp only [fZ]
      have hmul : ((2 * (k - 1) - 1 : ℕ) : ℤ) * m =
          ((k - 1 : ℕ) : ℤ) * m + ((k - 2 : ℕ) : ℤ) * m := by
        have h1 : 2 * (k - 1) - 1 = (k - 1) + (k - 2) := by omega
        rw [h1]; push_cast; ring
      omega
  have hx_ge_L2a : L2a ≤ xZ := Finset.le_max' Lset L2a hL2a_mem
  have hx_ge_L2b : L2b ≤ xZ := Finset.le_max' Lset L2b hL2b_mem
  have hx_le_m : x ≤ m := by omega
  refine ⟨x, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · dsimp only [L0] at hxZ_ge_L0; omega
  · omega
  · omega
  · obtain ⟨q, hq⟩ := hpar_Lset xZ (Finset.max'_mem Lset hL_ne)
    refine ⟨q.toNat, ?_⟩
    omega
  · dsimp only [L2a] at hx_ge_L2a; omega
  · dsimp only [L2b] at hx_ge_L2b; omega
  · omega
  · omega
  · intro H hHE1 hHodd
    have hmem : fZ H - ((k - 2 : ℕ) : ℤ) * m ∈ Lset :=
      Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hHE1, hHodd⟩, rfl⟩)
    have hle : fZ H - ((k - 2 : ℕ) : ℤ) * m ≤ xZ := Finset.le_max' Lset _ hmem
    dsimp only [fZ, fN, E1] at hle
    have hmul : ((k - 1 : ℕ) : ℤ) * m = ((k - 2 : ℕ) : ℤ) * m + m := by
      have h1 : k - 1 = (k - 2) + 1 := by omega
      rw [h1]; push_cast; ring
    omega
  · intro H hHE1 hHev
    have hle := hx_le_U1 H hHE1 hHev
    dsimp only [fZ, fN, E1] at hle
    omega

private lemma cycle_rows_realizable :
    ∀ n : ℕ, 3 ≤ n → ∀ (m : ℕ) (a d : ℕ → ℕ),
      (∀ i ∈ Finset.range n, a i ≤ m ∧ Nat.dist (a i) (a ((i + 1) % n)) ≤ d i ∧
        d i ≤ a i + a ((i + 1) % n) ∧ d i + a i + a ((i + 1) % n) ≤ 2 * m ∧
        Even (a i + a ((i + 1) % n) + d i)) →
      (∀ H : Finset ℕ, H ⊆ Finset.range n → Odd H.card →
        (∑ i ∈ H, d i) + (∑ i ∈ Finset.range n \ H, (m - d i)) ≤ (n - 1) * m) →
      ∃ X : ℕ → Finset ℕ, ∀ i ∈ Finset.range n,
        X i ⊆ Finset.range m ∧ (X i).card = a i ∧ sdiffCard (X i) (X ((i + 1) % n)) = d i := by
  classical
  intro n
  induction n with
  | zero => intro h; omega
  | succ k ih =>
    intro hk m a d hpair hcut
    by_cases hk2 : k = 2
    · subst hk2
      have hp0 := hpair 0 (by simp)
      have hp1 := hpair 1 (by simp)
      have hp2 := hpair 2 (by simp)
      simp only [show (0 + 1) % 3 = 1 by decide, show (1 + 1) % 3 = 2 by decide,
        show (2 + 1) % 3 = 0 by decide] at hp0 hp1 hp2
      have hd0_le : d 0 ≤ m := pair_dist_le_m hp0.2.2.1 hp0.2.2.2.1
      have hd1_le : d 1 ≤ m := pair_dist_le_m hp1.2.2.1 hp1.2.2.2.1
      have hd2_le : d 2 ≤ m := pair_dist_le_m hp2.2.2.1 hp2.2.2.2.1
      have hcut0 := hcut {0} (by decide) (by simp)
      have hcut1 := hcut {1} (by decide) (by simp)
      have hcut2 := hcut {2} (by decide) (by simp)
      have hcut012 := hcut {0, 1, 2} (by decide) (by decide)
      have hr3 : Finset.range 3 = {0, 1, 2} := by decide
      rw [hr3] at hcut0 hcut1 hcut2 hcut012
      have hs0 : ({0, 1, 2} : Finset ℕ) \ {0} = {1, 2} := by decide
      have hs1 : ({0, 1, 2} : Finset ℕ) \ {1} = {0, 2} := by decide
      have hs2 : ({0, 1, 2} : Finset ℕ) \ {2} = {0, 1} := by decide
      have hs012 : ({0, 1, 2} : Finset ℕ) \ {0, 1, 2} = ∅ := by decide
      rw [hs0] at hcut0; rw [hs1] at hcut1; rw [hs2] at hcut2; rw [hs012] at hcut012
      simp only [Finset.sum_singleton, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
        Finset.sum_pair (by decide : (0 : ℕ) ≠ 2), Finset.sum_pair (by decide : (0 : ℕ) ≠ 1),
        Finset.sum_empty, add_zero] at hcut0 hcut1 hcut2 hcut012
      have hsum012 : ∑ i ∈ ({0, 1, 2} : Finset ℕ), d i = d 0 + d 1 + d 2 := by
        rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring
      rw [hsum012] at hcut012
      obtain ⟨Y0, Y1, Y2, hY0R, hY1R, hY2R, hY0c, hY1c, hY2c, hd0, hd1, hd2⟩ :=
        cycle_rows_three hp0.1 hp1.1 hp2.1
          hp0.2.1 hp0.2.2.1 hp0.2.2.2.1 hp0.2.2.2.2
          hp1.2.1 hp1.2.2.1 hp1.2.2.2.1 hp1.2.2.2.2
          hp2.2.1 hp2.2.2.1 hp2.2.2.2.1 hp2.2.2.2.2
          (by omega) (by omega) (by omega) (by omega)
      refine ⟨fun i => if i = 0 then Y0 else if i = 1 then Y1 else Y2, ?_⟩
      intro i hi
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
        have := Finset.mem_range.mp hi; omega
      rcases hi3 with rfl | rfl | rfl
      · simpa using ⟨hY0R, hY0c, hd0⟩
      · simpa using ⟨hY1R, hY1c, hd1⟩
      · simpa using ⟨hY2R, hY2c, hd2⟩
    · have hk3 : 3 ≤ k := by omega
      obtain ⟨x, hx_lo, hx_hi, hx_sum, hx_ev, ⟨ht0, ht1, ht2, htsum⟩, hcut_odd, hcut_ev⟩ :=
        exists_chord_dist hk3 hpair hcut
      -- Cycle 1 of length k
      let d1 : ℕ → ℕ := fun i => if i = k - 1 then x else d i
      have hpair1 : ∀ i ∈ Finset.range k, a i ≤ m ∧ Nat.dist (a i) (a ((i + 1) % k)) ≤ d1 i ∧
          d1 i ≤ a i + a ((i + 1) % k) ∧ d1 i + a i + a ((i + 1) % k) ≤ 2 * m ∧
          Even (a i + a ((i + 1) % k) + d1 i) := by
        intro i hi
        have hilt : i < k := Finset.mem_range.mp hi
        by_cases hik : i = k - 1
        · subst hik
          have hmod : (k - 1 + 1) % k = 0 := by
            have : k - 1 + 1 = k := by omega
            rw [this, Nat.mod_self]
          have hpk1 := hpair (k - 1) (Finset.mem_range.mpr (by omega))
          simp only [d1, ↓reduceIte, hmod]
          exact ⟨hpk1.1, hx_lo, hx_hi, hx_sum, hx_ev⟩
        · have hmod1 : (i + 1) % k = i + 1 := Nat.mod_eq_of_lt (by omega)
          have hmod2 : (i + 1) % (k + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
          have hpi := hpair i (Finset.mem_range.mpr (by omega))
          rw [hmod2] at hpi
          simp only [d1, hik, ↓reduceIte, hmod1]
          exact hpi
      have hcut1 : ∀ H : Finset ℕ, H ⊆ Finset.range k → Odd H.card →
          (∑ i ∈ H, d1 i) + (∑ i ∈ Finset.range k \ H, (m - d1 i)) ≤ (k - 1) * m := by
        intro H hHk hHodd
        let H' := H ∩ Finset.range (k - 1)
        have hH'_sub : H' ⊆ Finset.range (k - 1) := Finset.inter_subset_right
        have hk1_not_H' : k - 1 ∉ H' := fun h =>
          (Finset.mem_range.mp (Finset.mem_inter.mp h).2).false
        by_cases hk1H : k - 1 ∈ H
        · have hH_eq : H = insert (k - 1) H' := by
            ext i
            simp only [H', Finset.mem_insert, Finset.mem_inter, Finset.mem_range]
            constructor
            · intro hi
              have hilt : i < k := Finset.mem_range.mp (hHk hi)
              by_cases heq : i = k - 1
              · exact Or.inl heq
              · exact Or.inr ⟨hi, by omega⟩
            · rintro (rfl | ⟨hi, _⟩)
              · exact hk1H
              · exact hi
          have hC_eq : Finset.range k \ H = Finset.range (k - 1) \ H' := by
            ext i
            simp only [H', Finset.mem_sdiff, Finset.mem_range, Finset.mem_inter]
            constructor
            · rintro ⟨hilt, hnot⟩
              refine ⟨?_, fun h => hnot h.1⟩
              by_cases heq : i = k - 1
              · subst heq; exact absurd hk1H hnot
              · omega
            · rintro ⟨hilt, hnot⟩
              exact ⟨by omega, fun hi => hnot ⟨hi, hilt⟩⟩
          have hcard : H.card = H'.card + 1 := by
            rw [hH_eq, Finset.card_insert_of_notMem hk1_not_H']
          have hHev' : Even H'.card := by
            obtain ⟨t, ht⟩ := hHodd; exact ⟨t, by omega⟩
          have hsumH : ∑ i ∈ H, d1 i = x + ∑ i ∈ H', d i := by
            rw [hH_eq, Finset.sum_insert hk1_not_H']
            simp only [d1, ↓reduceIte]
            congr 1
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hilt : i < k - 1 := Finset.mem_range.mp (hH'_sub hi)
            simp [show i ≠ k - 1 by omega]
          have hsumC : ∑ i ∈ Finset.range k \ H, (m - d1 i) =
              ∑ i ∈ Finset.range (k - 1) \ H', (m - d i) := by
            rw [hC_eq]
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hilt : i < k - 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
            simp [d1, show i ≠ k - 1 by omega]
          rw [hsumH, hsumC]
          have hb := hcut_ev H' hH'_sub hHev'
          omega
        · have hH_eq : H = H' := by
            ext i
            simp only [H', Finset.mem_inter, Finset.mem_range]
            constructor
            · intro hi
              have hilt : i < k := Finset.mem_range.mp (hHk hi)
              refine ⟨hi, ?_⟩
              by_cases heq : i = k - 1
              · subst heq; exact absurd hi hk1H
              · omega
            · exact fun h => h.1
          have hC_eq : Finset.range k \ H = insert (k - 1) (Finset.range (k - 1) \ H') := by
            ext i
            simp only [H', Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, Finset.mem_inter]
            constructor
            · rintro ⟨hilt, hnot⟩
              by_cases heq : i = k - 1
              · exact Or.inl heq
              · exact Or.inr ⟨by omega, fun h => hnot h.1⟩
            · rintro (rfl | ⟨hilt, hnot⟩)
              · exact ⟨by omega, hk1H⟩
              · exact ⟨by omega, fun hi => hnot ⟨hi, hilt⟩⟩
          have hk1_not_C : k - 1 ∉ Finset.range (k - 1) \ H' := by simp
          have hsumH : ∑ i ∈ H, d1 i = ∑ i ∈ H', d i := by
            rw [hH_eq]
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hilt : i < k - 1 := Finset.mem_range.mp (hH'_sub hi)
            simp [d1, show i ≠ k - 1 by omega]
          have hsumC : ∑ i ∈ Finset.range k \ H, (m - d1 i) =
              (m - x) + ∑ i ∈ Finset.range (k - 1) \ H', (m - d i) := by
            rw [hC_eq, Finset.sum_insert hk1_not_C]
            simp only [d1, ↓reduceIte]
            congr 1
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hilt : i < k - 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
            simp [show i ≠ k - 1 by omega]
          rw [hsumH, hsumC]
          have hb := hcut_odd H' hH'_sub (by rw [← hH_eq]; exact hHodd)
          omega
      obtain ⟨X1, hX1⟩ := ih hk3 m a d1 hpair1 hcut1
      -- Cycle 2: triangle on (a (k-1), a k, a 0) with distances (d (k-1), d k, x)
      have hpk1 := hpair (k - 1) (Finset.mem_range.mpr (by omega))
      have hmod_k1 : (k - 1 + 1) % (k + 1) = k := by
        have : k - 1 + 1 = k := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [hmod_k1] at hpk1
      have hpk := hpair k (Finset.mem_range.mpr (by omega))
      have hmod_k : (k + 1) % (k + 1) = 0 := Nat.mod_self (k + 1)
      rw [hmod_k] at hpk
      have hp0 := hpair 0 (Finset.mem_range.mpr (by omega))
      have hx_lo' : Nat.dist (a 0) (a (k - 1)) ≤ x := by rw [Nat.dist_comm]; exact hx_lo
      have hx_hi' : x ≤ a 0 + a (k - 1) := by omega
      have hx_sum' : x + a 0 + a (k - 1) ≤ 2 * m := by omega
      have hx_ev' : Even (a 0 + a (k - 1) + x) := by
        have : a 0 + a (k - 1) + x = a (k - 1) + a 0 + x := by ring
        rw [this]; exact hx_ev
      obtain ⟨Y0, Y1, Y2, hY0R, hY1R, hY2R, hY0c, hY1c, hY2c, hYd0, hYd1, hYd2⟩ :=
        cycle_rows_three hpk1.1 hpk.1 hp0.1
          hpk1.2.1 hpk1.2.2.1 hpk1.2.2.2.1 hpk1.2.2.2.2
          hpk.2.1 hpk.2.2.1 hpk.2.2.2.1 hpk.2.2.2.2
          hx_lo' hx_hi' hx_sum' hx_ev'
          ht0 ht1 ht2 htsum
      -- Align (Y0, Y2) onto (X1 (k - 1), X1 0)
      have hX1_k1 := hX1 (k - 1) (Finset.mem_range.mpr (by omega))
      have hX1_0 := hX1 0 (Finset.mem_range.mpr (by omega))
      have hmod_k1' : (k - 1 + 1) % k = 0 := by
        have : k - 1 + 1 = k := by omega
        rw [this, Nat.mod_self]
      rw [hmod_k1'] at hX1_k1
      have hX1_sdiff : sdiffCard (X1 (k - 1)) (X1 0) = x := by
        simpa [d1] using hX1_k1.2.2
      have hY_sdiff : sdiffCard Y0 Y2 = x := by
        rw [sdiffCard_comm]; exact hYd2
      obtain ⟨f, hf_inj, hfR, hfY0, hfY2⟩ :=
        align_pair hX1_k1.1 hX1_0.1 hY0R hY2R
          (by rw [hX1_k1.2.1, hY0c]) (by rw [hX1_0.2.1, hY2c])
          (by rw [hX1_sdiff, hY_sdiff])
      have hsdiff_image : ∀ A B : Finset ℕ, sdiffCard (A.image f) (B.image f) = sdiffCard A B := by
        intro A B
        unfold sdiffCard
        rw [← Finset.image_sdiff _ _ hf_inj, ← Finset.image_sdiff _ _ hf_inj,
          Finset.card_image_of_injective _ hf_inj, Finset.card_image_of_injective _ hf_inj]
      -- Assemble X on Finset.range (k + 1)
      let X : ℕ → Finset ℕ := fun i => if i < k then X1 i else Y1.image f
      refine ⟨X, ?_⟩
      intro i hi
      have hilt : i < k + 1 := Finset.mem_range.mp hi
      by_cases hik : i < k
      · by_cases hik1 : i = k - 1
        · subst hik1
          have hmod_j : (k - 1 + 1) % (k + 1) = k := hmod_k1
          have hXk1 : X (k - 1) = X1 (k - 1) := by simp [X, hik]
          have hXk : X k = Y1.image f := by simp [X]
          rw [hmod_j, hXk1, hXk]
          refine ⟨hX1_k1.1, hX1_k1.2.1, ?_⟩
          rw [← hfY0, hsdiff_image, hYd0]
        · have hmod1 : (i + 1) % (k + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
          have hmod2 : (i + 1) % k = i + 1 := Nat.mod_eq_of_lt (by omega)
          have hi1_lt : i + 1 < k := by omega
          have hX1i := hX1 i (Finset.mem_range.mpr hik)
          rw [hmod2] at hX1i
          simp only [X, hik, hmod1, hi1_lt, ↓reduceIte]
          refine ⟨hX1i.1, hX1i.2.1, ?_⟩
          simpa [d1, hik1] using hX1i.2.2
      · have hik_eq : i = k := by omega
        rw [hik_eq]
        have hmod_j : (k + 1) % (k + 1) = 0 := hmod_k
        have hXk : X k = Y1.image f := by simp [X]
        have hX0 : X 0 = X1 0 := by simp [X, show 0 < k by omega]
        rw [hmod_j, hXk, hX0]
        refine ⟨?_, ?_, ?_⟩
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
          exact hfR z (hY1R hz)
        · rw [Finset.card_image_of_injective _ hf_inj, hY1c]
        · rw [← hfY2, hsdiff_image, hYd1]

theorem Conjectures.Goldbach.Hpl18vCycleRows : (by
  classical
  exact
    ∀ (n m : ℕ) (a d : ℕ → ℕ), 3 ≤ n →
    let V := Finset.range n
    let R := Finset.range m
    let j := fun i : ℕ => (i + 1) % n
    ((∃ X : ℕ → Finset ℕ, ∀ i ∈ V, X i ⊆ R ∧ (X i).card = a i ∧
      (X i \ X (j i)).card + (X (j i) \ X i).card = d i) ↔
     ((∀ i ∈ V, a i ≤ m ∧ Nat.dist (a i) (a (j i)) ≤ d i ∧
       d i ≤ a i + a (j i) ∧ d i + a i + a (j i) ≤ 2*m ∧ Even (a i + a (j i) + d i)) ∧
      ∀ H : Finset ℕ, H ⊆ V → Odd H.card →
        (∑ i ∈ H, d i) + (∑ i ∈ V \ H, (m-d i)) ≤ (n-1)*m))) := by
  classical
  intro n m a d hn V R j
  constructor
  · exact cycle_rows_forward hn
  · rintro ⟨hpair, hcut⟩
    exact cycle_rows_realizable n hn m a d hpair hcut
