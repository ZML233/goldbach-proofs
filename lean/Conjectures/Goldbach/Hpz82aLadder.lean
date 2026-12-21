import Mathlib

theorem Conjectures.Goldbach.Hpz82aLadder : (by
  classical
  exact
    ∀ (n k : ℕ),
      let L := (Finset.range n).powersetCard k
      let U := fun S T : Finset ℕ =>
        ∑ i ∈ S, if i+1 < n ∧ i+1 ∉ S ∧ insert (i+1) (S.erase i) = T
          then Real.sqrt (((i+1 : ℕ) : ℝ) * ((n-1-i : ℕ) : ℝ)) else 0
      ∀ S ∈ L, ∀ T ∈ L,
        (∑ R ∈ L, U S R * U T R) - (∑ R ∈ L, U R S * U R T) =
          if S = T then (k : ℝ) * ((n-1 : ℕ) : ℝ) - 2 * (∑ i ∈ S, (i : ℝ)) else 0) := by
  classical
  intro n k L U S hS T hT
  let wt : ℕ → ℝ := fun i => Real.sqrt (((i + 1 : ℕ) : ℝ) * ((n - 1 - i : ℕ) : ℝ))
  let w2 : ℕ → ℝ := fun i => ((i + 1 : ℕ) : ℝ) * ((n - 1 - i : ℕ) : ℝ)
  have hwt_sq : ∀ i : ℕ, wt i * wt i = w2 i := by
    intro i
    dsimp only [wt, w2]
    exact Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hS_sub : S ⊆ Finset.range n := (Finset.mem_powersetCard.mp hS).1
  have hS_card : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hT_sub : T ⊆ Finset.range n := (Finset.mem_powersetCard.mp hT).1
  have hmv_mem : ∀ A ∈ L, ∀ i ∈ A, i + 1 < n → i + 1 ∉ A →
      insert (i + 1) (A.erase i) ∈ L := by
    intro A hA i hi hlt hni
    rcases Finset.mem_powersetCard.mp hA with ⟨hAsub, hAcard⟩
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range] at hx ⊢
      rcases hx with rfl | ⟨_, hxA⟩
      · exact hlt
      · exact Finset.mem_range.mp (hAsub hxA)
    · rw [Finset.card_insert_of_notMem (by simp [hni]), Finset.card_erase_of_mem hi]
      have hpos : 0 < A.card := Finset.card_pos.mpr ⟨i, hi⟩
      omega
  have hmv_inv_mem : ∀ A ∈ L, ∀ i : ℕ, i + 1 < n → i + 1 ∈ A → i ∉ A →
      insert i (A.erase (i + 1)) ∈ L := by
    intro A hA i hlt hi1 hni
    rcases Finset.mem_powersetCard.mp hA with ⟨hAsub, hAcard⟩
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range] at hx ⊢
      rcases hx with rfl | ⟨_, hxA⟩
      · omega
      · exact Finset.mem_range.mp (hAsub hxA)
    · rw [Finset.card_insert_of_notMem (by simp [hni]), Finset.card_erase_of_mem hi1]
      have hpos : 0 < A.card := Finset.card_pos.mpr ⟨i + 1, hi1⟩
      omega
  have hU_eq_range : ∀ A B : Finset ℕ, A ⊆ Finset.range n →
      U A B = ∑ i ∈ Finset.range n,
        if i ∈ A ∧ i + 1 < n ∧ i + 1 ∉ A ∧ insert (i + 1) (A.erase i) = B
        then wt i else 0 := by
    intro A B hAsub
    dsimp only [U, wt]
    trans ∑ i ∈ A,
        if i ∈ A ∧ i + 1 < n ∧ i + 1 ∉ A ∧ insert (i + 1) (A.erase i) = B
        then Real.sqrt (((i + 1 : ℕ) : ℝ) * ((n - 1 - i : ℕ) : ℝ)) else 0
    · exact Finset.sum_congr rfl fun i hi => by simp only [hi, true_and]
    · exact Finset.sum_subset hAsub fun i _ hni => by simp only [hni, false_and, ↓reduceIte]
  have hU_rev : ∀ R A : Finset ℕ, R ⊆ Finset.range n →
      U R A = ∑ i ∈ Finset.range n,
        if i + 1 < n ∧ i + 1 ∈ A ∧ i ∉ A ∧ insert i (A.erase (i + 1)) = R
        then wt i else 0 := by
    intro R A hRsub
    rw [hU_eq_range R A hRsub]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : (i ∈ R ∧ i + 1 < n ∧ i + 1 ∉ R ∧ insert (i + 1) (R.erase i) = A) ↔
        (i + 1 < n ∧ i + 1 ∈ A ∧ i ∉ A ∧ insert i (A.erase (i + 1)) = R) := by
      constructor
      · rintro ⟨hiR, hlt, hni1R, rfl⟩
        refine ⟨hlt, by simp, ?_, ?_⟩
        · simp [Nat.ne_of_lt (Nat.lt_succ_self i)]
        · ext x
          simp only [Finset.mem_insert, Finset.mem_erase]
          by_cases h1 : x = i
          · subst h1; simp [hiR]
          · by_cases h2 : x = i + 1
            · subst h2; simp [hni1R]
            · simp [h1, h2]
      · rintro ⟨hlt, hi1A, hniA, rfl⟩
        refine ⟨by simp, hlt, ?_, ?_⟩
        · simp [Nat.ne_of_gt (Nat.lt_succ_self i)]
        · ext x
          simp only [Finset.mem_insert, Finset.mem_erase]
          by_cases h1 : x = i
          · subst h1; simp [hniA]
          · by_cases h2 : x = i + 1
            · subst h2; simp [hi1A]
            · simp [h1, h2]
    by_cases hc : i ∈ R ∧ i + 1 < n ∧ i + 1 ∉ R ∧ insert (i + 1) (R.erase i) = A
    · rw [if_pos hc, if_pos (hiff.mp hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
  have hfwd_eq : ∑ R ∈ L, U S R * U T R =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        if i ∈ S ∧ i + 1 < n ∧ i + 1 ∉ S ∧ j ∈ T ∧ j + 1 < n ∧ j + 1 ∉ T ∧
           insert (i + 1) (S.erase i) = insert (j + 1) (T.erase j)
        then wt i * wt j else 0 := by
    have hstep : ∀ R ∈ L, U S R * U T R =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          if (i ∈ S ∧ i + 1 < n ∧ i + 1 ∉ S ∧ insert (i + 1) (S.erase i) = R) ∧
             (j ∈ T ∧ j + 1 < n ∧ j + 1 ∉ T ∧ insert (j + 1) (T.erase j) = R)
          then wt i * wt j else 0 := by
      intro R _
      rw [hU_eq_range S R hS_sub, hU_eq_range T R hT_sub, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hc : i ∈ S ∧ i + 1 < n ∧ i + 1 ∉ S ∧ j ∈ T ∧ j + 1 < n ∧ j + 1 ∉ T ∧
        insert (i + 1) (S.erase i) = insert (j + 1) (T.erase j)
    · rcases hc with ⟨hiS, hilt, hni1S, hjT, hjlt, hnj1T, heq⟩
      have hRmem : insert (i + 1) (S.erase i) ∈ L := hmv_mem S hS i hiS hilt hni1S
      rw [if_pos ⟨hiS, hilt, hni1S, hjT, hjlt, hnj1T, heq⟩]
      rw [Finset.sum_eq_single (insert (i + 1) (S.erase i))]
      · rw [if_pos ⟨⟨hiS, hilt, hni1S, rfl⟩, ⟨hjT, hjlt, hnj1T, heq.symm⟩⟩]
      · intro R _ hne
        rw [if_neg]
        rintro ⟨⟨_, _, _, h1⟩, _⟩
        exact hne h1.symm
      · intro hnot; exact absurd hRmem hnot
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun R _ => ?_
      rw [if_neg]
      rintro ⟨⟨hiS, hilt, hni1S, h1⟩, ⟨hjT, hjlt, hnj1T, h2⟩⟩
      exact hc ⟨hiS, hilt, hni1S, hjT, hjlt, hnj1T, h1.trans h2.symm⟩
  have hbwd_eq : ∑ R ∈ L, U R S * U R T =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        if i + 1 < n ∧ i + 1 ∈ S ∧ i ∉ S ∧ j + 1 < n ∧ j + 1 ∈ T ∧ j ∉ T ∧
           insert i (S.erase (i + 1)) = insert j (T.erase (j + 1))
        then wt i * wt j else 0 := by
    have hstep : ∀ R ∈ L, U R S * U R T =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          if (i + 1 < n ∧ i + 1 ∈ S ∧ i ∉ S ∧ insert i (S.erase (i + 1)) = R) ∧
             (j + 1 < n ∧ j + 1 ∈ T ∧ j ∉ T ∧ insert j (T.erase (j + 1)) = R)
          then wt i * wt j else 0 := by
      intro R hR
      have hRsub : R ⊆ Finset.range n := (Finset.mem_powersetCard.mp hR).1
      rw [hU_rev R S hRsub, hU_rev R T hRsub, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hc : i + 1 < n ∧ i + 1 ∈ S ∧ i ∉ S ∧ j + 1 < n ∧ j + 1 ∈ T ∧ j ∉ T ∧
        insert i (S.erase (i + 1)) = insert j (T.erase (j + 1))
    · rcases hc with ⟨hilt, hi1S, hniS, hjlt, hj1T, hnjT, heq⟩
      have hRmem : insert i (S.erase (i + 1)) ∈ L := hmv_inv_mem S hS i hilt hi1S hniS
      rw [if_pos ⟨hilt, hi1S, hniS, hjlt, hj1T, hnjT, heq⟩]
      rw [Finset.sum_eq_single (insert i (S.erase (i + 1)))]
      · rw [if_pos ⟨⟨hilt, hi1S, hniS, rfl⟩, ⟨hjlt, hj1T, hnjT, heq.symm⟩⟩]
      · intro R _ hne
        rw [if_neg]
        rintro ⟨⟨_, _, _, h1⟩, _⟩
        exact hne h1.symm
      · intro hnot; exact absurd hRmem hnot
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun R _ => ?_
      rw [if_neg]
      rintro ⟨⟨hilt, hi1S, hniS, h1⟩, ⟨hjlt, hj1T, hnjT, h2⟩⟩
      exact hc ⟨hilt, hi1S, hniS, hjlt, hj1T, hnjT, h1.trans h2.symm⟩
  rw [hfwd_eq, hbwd_eq]
  by_cases hST : S = T
  · subst hST
    rw [if_pos rfl]
    have hdiag_f : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (if i ∈ S ∧ i + 1 < n ∧ i + 1 ∉ S ∧ j ∈ S ∧ j + 1 < n ∧ j + 1 ∉ S ∧
           insert (i + 1) (S.erase i) = insert (j + 1) (S.erase j)
        then wt i * wt j else 0) =
        ∑ i ∈ Finset.range n, if i ∈ S ∧ i + 1 < n ∧ i + 1 ∉ S then w2 i else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      by_cases hci : i ∈ S ∧ i + 1 < n ∧ i + 1 ∉ S
      · rcases hci with ⟨hiS, hilt, hni1S⟩
        rw [if_pos ⟨hiS, hilt, hni1S⟩]
        rw [Finset.sum_eq_single i]
        · rw [if_pos ⟨hiS, hilt, hni1S, hiS, hilt, hni1S, rfl⟩, hwt_sq]
        · intro j _ hne
          rw [if_neg]
          rintro ⟨_, _, _, hjS, _, hnj1S, heq⟩
          have hnot_in : i ∉ insert (i + 1) (S.erase i) := by simp
          rw [heq] at hnot_in
          have hij1 : i = j + 1 := by
            by_contra h1
            exact hnot_in (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hiS⟩))
          have hnot_j : j ∉ insert (j + 1) (S.erase j) := by simp
          rw [← heq] at hnot_j
          have hji1 : j = i + 1 := by
            by_contra h1
            exact hnot_j (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hjS⟩))
          omega
        · intro hnot; exact absurd hi hnot
      · rw [if_neg hci]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [if_neg]
        rintro ⟨hiS, hilt, hni1S, _⟩
        exact hci ⟨hiS, hilt, hni1S⟩
    have hdiag_b : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (if i + 1 < n ∧ i + 1 ∈ S ∧ i ∉ S ∧ j + 1 < n ∧ j + 1 ∈ S ∧ j ∉ S ∧
           insert i (S.erase (i + 1)) = insert j (S.erase (j + 1))
        then wt i * wt j else 0) =
        ∑ i ∈ Finset.range n, if i + 1 < n ∧ i + 1 ∈ S ∧ i ∉ S then w2 i else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      by_cases hci : i + 1 < n ∧ i + 1 ∈ S ∧ i ∉ S
      · rcases hci with ⟨hilt, hi1S, hniS⟩
        rw [if_pos ⟨hilt, hi1S, hniS⟩]
        rw [Finset.sum_eq_single i]
        · rw [if_pos ⟨hilt, hi1S, hniS, hilt, hi1S, hniS, rfl⟩, hwt_sq]
        · intro j _ hne
          rw [if_neg]
          rintro ⟨_, _, _, _, hj1S, hnjS, heq⟩
          have hnot_i : i + 1 ∉ insert i (S.erase (i + 1)) := by simp
          rw [heq] at hnot_i
          have h1 : i + 1 = j := by
            by_contra hne'
            exact hnot_i (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega, hi1S⟩))
          have hnot_j : j + 1 ∉ insert j (S.erase (j + 1)) := by simp
          rw [← heq] at hnot_j
          have h2 : j + 1 = i := by
            by_contra hne'
            exact hnot_j (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega, hj1S⟩))
          omega
        · intro hnot; exact absurd hi hnot
      · rw [if_neg hci]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [if_neg]
        rintro ⟨hilt, hi1S, hniS, _⟩
        exact hci ⟨hilt, hi1S, hniS⟩
    rw [hdiag_f, hdiag_b, ← Finset.sum_sub_distrib]
    let ind : ℕ → ℝ := fun i => if i ∈ S then 1 else 0
    have hdiff_eq : ∑ i ∈ Finset.range n,
        ((if i ∈ S ∧ i + 1 < n ∧ i + 1 ∉ S then w2 i else 0) -
         (if i + 1 < n ∧ i + 1 ∈ S ∧ i ∉ S then w2 i else 0)) =
        ∑ i ∈ Finset.range n, (ind i - ind (i + 1)) * (if i + 1 < n then w2 i else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [ind]
      by_cases hlt : i + 1 < n <;> by_cases h1 : i ∈ S <;> by_cases h2 : i + 1 ∈ S <;>
        simp [hlt, h1, h2]
    rw [hdiff_eq]
    have hsub_sum : ∑ i ∈ Finset.range n, (ind i - ind (i + 1)) * (if i + 1 < n then w2 i else 0) =
        ∑ i ∈ Finset.range n, ind i * (((n - 1 : ℕ) : ℝ) - 2 * (i : ℝ)) := by
      have hterm : ∀ i ∈ Finset.range n,
          (ind i - ind (i + 1)) * (if i + 1 < n then w2 i else 0) =
          ind i * w2 i - ind (i + 1) * w2 i := by
        intro i hi
        have hin : i < n := Finset.mem_range.mp hi
        by_cases hlt : i + 1 < n
        · simp only [hlt, ite_true]; ring
        · have heq : i = n - 1 := by omega
          have hw0 : w2 i = 0 := by dsimp only [w2]; rw [heq]; simp
          simp only [hlt, ite_false, mul_zero, hw0, sub_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      have hshift : ∑ i ∈ Finset.range n, ind (i + 1) * w2 i =
          ∑ i ∈ Finset.range n, ind i * (if i = 0 then 0 else w2 (i - 1)) := by
        cases n with
        | zero => simp
        | succ m =>
          rw [Finset.sum_range_succ, show w2 m = 0 by dsimp only [w2]; simp, mul_zero, add_zero]
          rw [Finset.sum_range_succ']
          simp only [ite_true, mul_zero, add_zero]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [hshift, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hin : i < n := Finset.mem_range.mp hi
      rw [← mul_sub]
      congr 1
      dsimp only [w2]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · simp only [hi0, ite_false]
        have h1 : 1 ≤ i := by omega
        have h2 : i ≤ n - 1 := by omega
        have h3 : n - 1 - (i - 1) = n - 1 - i + 1 := by omega
        rw [h3]
        push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
        ring
    rw [hsub_sum]
    have hsum_S : ∑ i ∈ Finset.range n, ind i * (((n - 1 : ℕ) : ℝ) - 2 * (i : ℝ)) =
        ∑ i ∈ S, (((n - 1 : ℕ) : ℝ) - 2 * (i : ℝ)) := by
      rw [← Finset.sum_subset hS_sub (fun i _ hni => by simp [ind, hni])]
      exact Finset.sum_congr rfl fun i hi => by simp [ind, hi]
    rw [hsum_S, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hS_card, ← Finset.mul_sum]
  · rw [if_neg hST]
    rw [Finset.sum_comm (s := Finset.range n) (t := Finset.range n)
      (f := fun i j => if i + 1 < n ∧ i + 1 ∈ S ∧ i ∉ S ∧ j + 1 < n ∧ j + 1 ∈ T ∧ j ∉ T ∧
          insert i (S.erase (i + 1)) = insert j (T.erase (j + 1))
        then wt i * wt j else 0)]
    suffices hpair : ∀ i j : ℕ,
        (i ∈ S ∧ i + 1 < n ∧ i + 1 ∉ S ∧ j ∈ T ∧ j + 1 < n ∧ j + 1 ∉ T ∧
           insert (i + 1) (S.erase i) = insert (j + 1) (T.erase j)) ↔
        (j + 1 < n ∧ j + 1 ∈ S ∧ j ∉ S ∧ i + 1 < n ∧ i + 1 ∈ T ∧ i ∉ T ∧
           insert j (S.erase (j + 1)) = insert i (T.erase (i + 1))) by
      have heq : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          (if i ∈ S ∧ i + 1 < n ∧ i + 1 ∉ S ∧ j ∈ T ∧ j + 1 < n ∧ j + 1 ∉ T ∧
              insert (i + 1) (S.erase i) = insert (j + 1) (T.erase j)
            then wt i * wt j else 0) =
          ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          (if j + 1 < n ∧ j + 1 ∈ S ∧ j ∉ S ∧ i + 1 < n ∧ i + 1 ∈ T ∧ i ∉ T ∧
              insert j (S.erase (j + 1)) = insert i (T.erase (i + 1))
            then wt j * wt i else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hc : i ∈ S ∧ i + 1 < n ∧ i + 1 ∉ S ∧ j ∈ T ∧ j + 1 < n ∧ j + 1 ∉ T ∧
            insert (i + 1) (S.erase i) = insert (j + 1) (T.erase j)
        · rw [if_pos hc, if_pos ((hpair i j).mp hc), mul_comm]
        · rw [if_neg hc, if_neg (fun h => hc ((hpair i j).mpr h))]
      exact sub_eq_zero.mpr heq
    intro i j
    constructor
    · rintro ⟨hiS, hilt, hni1S, hjT, hjlt, hnj1T, hR⟩
      have hij : i ≠ j := by
        intro heq
        subst heq
        apply hST
        ext x
        by_cases h1 : x = i
        · subst h1; simp [hiS, hjT]
        · by_cases h2 : x = i + 1
          · subst h2; simp [hni1S, hnj1T]
          · have hx := Finset.ext_iff.mp hR x
            simp only [Finset.mem_insert, Finset.mem_erase, h1, h2, false_or, ne_eq, not_false_eq_true, true_and] at hx
            exact hx
      have h1 : i ≠ j + 1 := by
        intro heq
        subst heq
        have hmem : j + 1 ∈ insert (j + 1) (T.erase j) := Finset.mem_insert_self _ _
        rw [← hR] at hmem
        simp at hmem
      have h2 : j ≠ i + 1 := by
        intro heq
        subst heq
        have hmem : i + 1 ∈ insert (i + 1) (S.erase i) := Finset.mem_insert_self _ _
        rw [hR] at hmem
        simp at hmem
      have hj1S : j + 1 ∈ S := by
        have hmem : j + 1 ∈ insert (j + 1) (T.erase j) := Finset.mem_insert_self _ _
        rw [← hR] at hmem
        simp only [Finset.mem_insert, Finset.mem_erase] at hmem
        rcases hmem with heq | ⟨_, hs⟩
        · omega
        · exact hs
      have hnjS : j ∉ S := by
        intro hjS
        have hmem : j ∈ insert (i + 1) (S.erase i) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hjS⟩)
        rw [hR] at hmem
        simp only [Finset.mem_insert, Finset.mem_erase] at hmem
        rcases hmem with heq | ⟨hne, _⟩
        · omega
        · exact hne rfl
      have hi1T : i + 1 ∈ T := by
        have hmem : i + 1 ∈ insert (i + 1) (S.erase i) := Finset.mem_insert_self _ _
        rw [hR] at hmem
        simp only [Finset.mem_insert, Finset.mem_erase] at hmem
        rcases hmem with heq | ⟨_, ht⟩
        · omega
        · exact ht
      have hniT : i ∉ T := by
        intro hiT
        have hmem : i ∈ insert (j + 1) (T.erase j) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hij, hiT⟩)
        rw [← hR] at hmem
        simp only [Finset.mem_insert, Finset.mem_erase] at hmem
        rcases hmem with heq | ⟨hne, _⟩
        · omega
        · exact hne rfl
      refine ⟨hjlt, hj1S, hnjS, hilt, hi1T, hniT, ?_⟩
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase]
      by_cases hx1 : x = j
      · rw [hx1]; simp [show j ≠ i by omega, show j ≠ i + 1 by omega, hjT]
      · by_cases hx2 : x = j + 1
        · subst hx2; simp [show j + 1 ≠ i by omega, show j + 1 ≠ i + 1 by omega, hnj1T]
        · by_cases hx3 : x = i
          · subst hx3; simp [hx1, hx2, hiS]
          · by_cases hx4 : x = i + 1
            · subst hx4; simp [hx1, hx2, hni1S]
            · have hx := Finset.ext_iff.mp hR x
              simp only [Finset.mem_insert, Finset.mem_erase, hx1, hx2, hx3, hx4, false_or, ne_eq, not_false_eq_true, true_and] at hx
              simp [hx1, hx2, hx3, hx4, hx]
    · rintro ⟨hjlt, hj1S, hnjS, hilt, hi1T, hniT, hR⟩
      have hij : i ≠ j := by
        intro heq
        subst heq
        apply hST
        ext x
        by_cases h1 : x = i
        · subst h1; simp [hnjS, hniT]
        · by_cases h2 : x = i + 1
          · subst h2; simp [hj1S, hi1T]
          · have hx := Finset.ext_iff.mp hR x
            simp only [Finset.mem_insert, Finset.mem_erase, h1, h2, false_or, ne_eq, not_false_eq_true, true_and] at hx
            exact hx
      have h1 : i ≠ j + 1 := by
        intro heq
        subst heq
        have hmem : j + 1 ∈ insert (j + 1) (T.erase (j + 1 + 1)) := Finset.mem_insert_self _ _
        rw [← hR] at hmem
        simp only [Finset.mem_insert, Finset.mem_erase] at hmem
        rcases hmem with heq | ⟨hne, _⟩
        · omega
        · exact hne rfl
      have h2 : j ≠ i + 1 := by
        intro heq
        subst heq
        have hmem : i + 1 ∈ insert (i + 1) (S.erase (i + 1 + 1)) := Finset.mem_insert_self _ _
        rw [hR] at hmem
        simp only [Finset.mem_insert, Finset.mem_erase] at hmem
        rcases hmem with heq | ⟨hne, _⟩
        · omega
        · exact hne rfl
      have hiS : i ∈ S := by
        have hmem : i ∈ insert i (T.erase (i + 1)) := Finset.mem_insert_self _ _
        rw [← hR] at hmem
        simp only [Finset.mem_insert, Finset.mem_erase] at hmem
        rcases hmem with heq | ⟨_, hs⟩
        · omega
        · exact hs
      have hni1S : i + 1 ∉ S := by
        intro hi1S
        have hmem : i + 1 ∈ insert j (S.erase (j + 1)) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega, hi1S⟩)
        rw [hR] at hmem
        simp only [Finset.mem_insert, Finset.mem_erase] at hmem
        rcases hmem with heq | ⟨hne, _⟩
        · omega
        · exact hne rfl
      have hjT : j ∈ T := by
        have hmem : j ∈ insert j (S.erase (j + 1)) := Finset.mem_insert_self _ _
        rw [hR] at hmem
        simp only [Finset.mem_insert, Finset.mem_erase] at hmem
        rcases hmem with heq | ⟨_, ht⟩
        · omega
        · exact ht
      have hnj1T : j + 1 ∉ T := by
        intro hj1T
        have hmem : j + 1 ∈ insert i (T.erase (i + 1)) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega, hj1T⟩)
        rw [← hR] at hmem
        simp only [Finset.mem_insert, Finset.mem_erase] at hmem
        rcases hmem with heq | ⟨hne, _⟩
        · omega
        · exact hne rfl
      refine ⟨hiS, hilt, hni1S, hjT, hjlt, hnj1T, ?_⟩
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase]
      by_cases hx1 : x = i + 1
      · subst hx1; simp [show i + 1 ≠ j by omega, show i + 1 ≠ j + 1 by omega, hi1T]
      · by_cases hx2 : x = i
        · rw [hx2]; simp [show i ≠ j by omega, show i ≠ j + 1 by omega, hniT]
        · by_cases hx3 : x = j + 1
          · subst hx3; simp [hx1, hx2, hj1S]
          · by_cases hx4 : x = j
            · subst hx4; simp [hx1, hx2, hnjS]
            · have hx := Finset.ext_iff.mp hR x
              simp only [Finset.mem_insert, Finset.mem_erase, hx1, hx2, hx3, hx4, false_or, ne_eq, not_false_eq_true, true_and] at hx
              simp [hx1, hx2, hx3, hx4, hx]
