import Mathlib

open Finset

private lemma atom_exists (I : Finset ℕ) (k j : ℕ → ℤ)
    (hne : I.Nonempty)
    (hb : ∀ i ∈ I, |k i| ≤ 2 ∧ |j i| ≤ 15 ∧ 0 ≤ k i * j i)
    (hsum : ∑ i ∈ I, k i = 0) :
    ∃ A ⊆ I, A.Nonempty ∧ A.card ≤ 3 ∧ (∑ i ∈ A, k i) = 0 ∧ |∑ i ∈ A, j i| ≤ 30 := by
  classical
  by_cases h0 : ∃ i ∈ I, k i = 0
  · obtain ⟨i, hi, hki⟩ := h0
    refine ⟨{i}, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact hi
    · exact Finset.singleton_nonempty i
    · simp
    · simp [hki]
    · rw [Finset.sum_singleton]
      exact le_trans (hb i hi).2.1 (by norm_num)
  · push Not at h0
    have hkval : ∀ i ∈ I, k i = 2 ∨ k i = 1 ∨ k i = -1 ∨ k i = -2 := by
      intro i hi
      have h1 := (abs_le.mp (hb i hi).1)
      have h2 := h0 i hi
      omega
    set P2 : Finset ℕ := I.filter (fun i => k i = 2) with hP2def
    set P1 : Finset ℕ := I.filter (fun i => k i = 1) with hP1def
    set N1 : Finset ℕ := I.filter (fun i => k i = -1) with hN1def
    set N2 : Finset ℕ := I.filter (fun i => k i = -2) with hN2def
    have hpt : ∀ i ∈ I, k i = 1 + (if k i = 2 then (1:ℤ) else 0) - 2 * (if k i = -1 then (1:ℤ) else 0) - 3 * (if k i = -2 then (1:ℤ) else 0) := by
      intro i hi
      rcases hkval i hi with h | h | h | h <;> simp [h]
    have hP2sum : (∑ i ∈ I, if k i = 2 then (1:ℤ) else 0) = (P2.card : ℤ) := by
      rw [← Finset.sum_filter, hP2def]
      simp
    have hN1sum : (∑ i ∈ I, if k i = -1 then (1:ℤ) else 0) = (N1.card : ℤ) := by
      rw [← Finset.sum_filter, hN1def]
      simp
    have hN2sum : (∑ i ∈ I, if k i = -2 then (1:ℤ) else 0) = (N2.card : ℤ) := by
      rw [← Finset.sum_filter, hN2def]
      simp
    have hsumI : ∑ i ∈ I, k i = (I.card : ℤ) + (P2.card : ℤ) - 2 * (N1.card : ℤ) - 3 * (N2.card : ℤ) := by
      calc ∑ i ∈ I, k i
          = ∑ i ∈ I, (1 + (if k i = 2 then (1:ℤ) else 0) - 2 * (if k i = -1 then (1:ℤ) else 0) - 3 * (if k i = -2 then (1:ℤ) else 0)) := Finset.sum_congr rfl hpt
        _ = (∑ i ∈ I, (1:ℤ)) + (∑ i ∈ I, if k i = 2 then (1:ℤ) else 0) - 2 * (∑ i ∈ I, if k i = -1 then (1:ℤ) else 0) - 3 * (∑ i ∈ I, if k i = -2 then (1:ℤ) else 0) := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ = (I.card : ℤ) + (P2.card : ℤ) - 2 * (N1.card : ℤ) - 3 * (N2.card : ℤ) := by
            rw [hP2sum, hN1sum, hN2sum]
            simp
    have hIeq : I = ((P2 ∪ P1) ∪ N1) ∪ N2 := by
      ext i
      simp only [hP2def, hP1def, hN1def, hN2def, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hi
        rcases hkval i hi with h | h | h | h
        · exact Or.inl (Or.inl (Or.inl ⟨hi, h⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hi, h⟩))
        · exact Or.inl (Or.inr ⟨hi, h⟩)
        · exact Or.inr ⟨hi, h⟩
      · rintro (((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
    have d21 : Disjoint P2 P1 := by
      rw [Finset.disjoint_left]
      intro i hi hj
      simp only [hP2def, hP1def, Finset.mem_filter] at hi hj
      omega
    have dU1 : Disjoint (P2 ∪ P1) N1 := by
      rw [Finset.disjoint_left]
      intro i hi hj
      simp only [hP2def, hP1def, hN1def, Finset.mem_union, Finset.mem_filter] at hi hj
      omega
    have dU2 : Disjoint ((P2 ∪ P1) ∪ N1) N2 := by
      rw [Finset.disjoint_left]
      intro i hi hj
      simp only [hP2def, hP1def, hN1def, hN2def, Finset.mem_union, Finset.mem_filter] at hi hj
      omega
    have hsplit : I.card = P2.card + P1.card + N1.card + N2.card := by
      calc I.card = (((P2 ∪ P1) ∪ N1) ∪ N2).card := by rw [hIeq]
        _ = ((P2 ∪ P1) ∪ N1).card + N2.card := Finset.card_union_of_disjoint dU2
        _ = (P2 ∪ P1).card + N1.card + N2.card := by rw [Finset.card_union_of_disjoint dU1]
        _ = P2.card + P1.card + N1.card + N2.card := by rw [Finset.card_union_of_disjoint d21]
    by_cases hP2 : P2.Nonempty
    · by_cases hN2 : N2.Nonempty
      · obtain ⟨x, hx⟩ := hP2
        obtain ⟨y, hy⟩ := hN2
        have hx' : x ∈ I.filter (fun i => k i = 2) := hP2def ▸ hx
        have hxI : x ∈ I := (Finset.mem_filter.mp hx').1
        have hxk : k x = 2 := (Finset.mem_filter.mp hx').2
        have hy' : y ∈ I.filter (fun i => k i = -2) := hN2def ▸ hy
        have hyI : y ∈ I := (Finset.mem_filter.mp hy').1
        have hyk : k y = -2 := (Finset.mem_filter.mp hy').2
        have hxy : x ≠ y := by
          intro h
          rw [h] at hxk
          omega
        have hx0 : 0 ≤ j x := by
          have h := (hb x hxI).2.2
          rw [hxk] at h
          linarith
        have hx15 : j x ≤ 15 := (abs_le.mp (hb x hxI).2.1).2
        have hy0 : j y ≤ 0 := by
          have h := (hb y hyI).2.2
          rw [hyk] at h
          linarith
        have hy15 : -15 ≤ j y := (abs_le.mp (hb y hyI).2.1).1
        refine ⟨{x, y}, ?_, ?_, ?_, ?_, ?_⟩
        · intro z hz
          rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz <;> rw [hz] <;> assumption
        · exact ⟨x, Finset.mem_insert_self x _⟩
        · rw [Finset.card_pair hxy]
          norm_num
        · rw [Finset.sum_pair hxy, hxk, hyk]
          norm_num
        · rw [Finset.sum_pair hxy, abs_le]
          constructor <;> omega
      · have hN2eq : N2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hN2
        have hP2c : 1 ≤ P2.card := Finset.card_pos.mpr hP2
        have heq : (N1.card : ℤ) = 2 * (P2.card : ℤ) + (P1.card : ℤ) := by
          have h := hsumI
          rw [hsum, hsplit, hN2eq] at h
          simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, add_zero] at h
          push_cast at h
          linarith
        have hN1c : 1 < N1.card := by
          have h1 : (1:ℤ) ≤ (P2.card : ℤ) := by exact_mod_cast hP2c
          have h2 : (0:ℤ) ≤ (P1.card : ℤ) := by exact_mod_cast Nat.zero_le P1.card
          have h3 : (1:ℤ) < (N1.card : ℤ) := by rw [heq]; linarith
          exact_mod_cast h3
        rw [Finset.one_lt_card] at hN1c
        obtain ⟨y1, hy1, y2, hy2, hy12⟩ := hN1c
        have hy1' : y1 ∈ I.filter (fun i => k i = -1) := hN1def ▸ hy1
        have hy1I : y1 ∈ I := (Finset.mem_filter.mp hy1').1
        have hy1k : k y1 = -1 := (Finset.mem_filter.mp hy1').2
        have hy2' : y2 ∈ I.filter (fun i => k i = -1) := hN1def ▸ hy2
        have hy2I : y2 ∈ I := (Finset.mem_filter.mp hy2').1
        have hy2k : k y2 = -1 := (Finset.mem_filter.mp hy2').2
        obtain ⟨x, hx⟩ := hP2
        have hx'' : x ∈ I.filter (fun i => k i = 2) := hP2def ▸ hx
        have hxI : x ∈ I := (Finset.mem_filter.mp hx'').1
        have hxk : k x = 2 := (Finset.mem_filter.mp hx'').2
        have hxy1 : x ≠ y1 := by
          intro h
          rw [h] at hxk
          omega
        have hxy2 : x ≠ y2 := by
          intro h
          rw [h] at hxk
          omega
        have hx0 : 0 ≤ j x := by
          have h := (hb x hxI).2.2
          rw [hxk] at h
          linarith
        have hx15 : j x ≤ 15 := (abs_le.mp (hb x hxI).2.1).2
        have hy1m : -15 ≤ j y1 := (abs_le.mp (hb y1 hy1I).2.1).1
        have hy10 : j y1 ≤ 0 := by
          have h := (hb y1 hy1I).2.2
          rw [hy1k] at h
          linarith
        have hy2m : -15 ≤ j y2 := (abs_le.mp (hb y2 hy2I).2.1).1
        have hy20 : j y2 ≤ 0 := by
          have h := (hb y2 hy2I).2.2
          rw [hy2k] at h
          linarith
        have hxnot : x ∉ ({y1, y2} : Finset ℕ) := by
          simp [hxy1, hxy2]
        refine ⟨insert x ({y1, y2} : Finset ℕ), ?_, ?_, ?_, ?_, ?_⟩
        · intro z hz
          rw [Finset.mem_insert] at hz
          rcases hz with hz | hz
          · rw [hz]; exact hxI
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz | hz
            · rw [hz]; exact hy1I
            · rw [hz]; exact hy2I
        · exact ⟨x, Finset.mem_insert_self x _⟩
        · rw [Finset.card_insert_of_notMem hxnot, Finset.card_pair hy12]
        · rw [Finset.sum_insert hxnot, Finset.sum_pair hy12, hxk, hy1k, hy2k]
          norm_num
        · rw [Finset.sum_insert hxnot, Finset.sum_pair hy12, abs_le]
          constructor <;> omega
    · have hP2eq : P2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP2
      by_cases hN2 : N2.Nonempty
      · have hN2c : 1 ≤ N2.card := Finset.card_pos.mpr hN2
        have heq : (P1.card : ℤ) = (N1.card : ℤ) + 2 * (N2.card : ℤ) := by
          have h := hsumI
          rw [hsum, hsplit, hP2eq] at h
          simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, add_zero] at h
          push_cast at h
          linarith
        have hP1c : 1 < P1.card := by
          have h1 : (1:ℤ) ≤ (N2.card : ℤ) := by exact_mod_cast hN2c
          have h2 : (0:ℤ) ≤ (N1.card : ℤ) := by exact_mod_cast Nat.zero_le N1.card
          have h3 : (1:ℤ) < (P1.card : ℤ) := by rw [heq]; linarith
          exact_mod_cast h3
        rw [Finset.one_lt_card] at hP1c
        obtain ⟨x1, hx1, x2, hx2, hx12⟩ := hP1c
        have hx1' : x1 ∈ I.filter (fun i => k i = 1) := hP1def ▸ hx1
        have hx1I : x1 ∈ I := (Finset.mem_filter.mp hx1').1
        have hx1k : k x1 = 1 := (Finset.mem_filter.mp hx1').2
        have hx2' : x2 ∈ I.filter (fun i => k i = 1) := hP1def ▸ hx2
        have hx2I : x2 ∈ I := (Finset.mem_filter.mp hx2').1
        have hx2k : k x2 = 1 := (Finset.mem_filter.mp hx2').2
        obtain ⟨y, hy⟩ := hN2
        have hy' : y ∈ I.filter (fun i => k i = -2) := hN2def ▸ hy
        have hyI : y ∈ I := (Finset.mem_filter.mp hy').1
        have hyk : k y = -2 := (Finset.mem_filter.mp hy').2
        have hyx1 : y ≠ x1 := by
          intro h
          rw [h] at hyk
          omega
        have hyx2 : y ≠ x2 := by
          intro h
          rw [h] at hyk
          omega
        have hy0 : j y ≤ 0 := by
          have h := (hb y hyI).2.2
          rw [hyk] at h
          linarith
        have hym : -15 ≤ j y := (abs_le.mp (hb y hyI).2.1).1
        have hx10 : 0 ≤ j x1 := by
          have h := (hb x1 hx1I).2.2
          rw [hx1k] at h
          linarith
        have hx1u : j x1 ≤ 15 := (abs_le.mp (hb x1 hx1I).2.1).2
        have hx20 : 0 ≤ j x2 := by
          have h := (hb x2 hx2I).2.2
          rw [hx2k] at h
          linarith
        have hx2u : j x2 ≤ 15 := (abs_le.mp (hb x2 hx2I).2.1).2
        have hynot : y ∉ ({x1, x2} : Finset ℕ) := by
          simp [hyx1, hyx2]
        refine ⟨insert y ({x1, x2} : Finset ℕ), ?_, ?_, ?_, ?_, ?_⟩
        · intro z hz
          rw [Finset.mem_insert] at hz
          rcases hz with hz | hz
          · rw [hz]; exact hyI
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz | hz
            · rw [hz]; exact hx1I
            · rw [hz]; exact hx2I
        · exact ⟨y, Finset.mem_insert_self y _⟩
        · rw [Finset.card_insert_of_notMem hynot, Finset.card_pair hx12]
        · rw [Finset.sum_insert hynot, Finset.sum_pair hx12, hyk, hx1k, hx2k]
          norm_num
        · rw [Finset.sum_insert hynot, Finset.sum_pair hx12, abs_le]
          constructor <;> omega
      · have hN2eq : N2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hN2
        have heq : P1.card = N1.card := by
          have h := hsumI
          rw [hsum, hsplit, hP2eq, hN2eq] at h
          simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, add_zero] at h
          push_cast at h
          linarith
        have hIpos : 0 < I.card := Finset.card_pos.mpr hne
        have hpos : 0 < P1.card := by
          rw [hsplit, hP2eq, hN2eq] at hIpos
          simp only [Finset.card_empty, add_zero] at hIpos
          omega
        have hP1ne : P1.Nonempty := Finset.card_pos.mp hpos
        have hN1ne : N1.Nonempty := by
          rw [← Finset.card_pos, ← heq]
          exact hpos
        obtain ⟨x, hx⟩ := hP1ne
        obtain ⟨y, hy⟩ := hN1ne
        have hx' : x ∈ I.filter (fun i => k i = 1) := hP1def ▸ hx
        have hxI : x ∈ I := (Finset.mem_filter.mp hx').1
        have hxk : k x = 1 := (Finset.mem_filter.mp hx').2
        have hy' : y ∈ I.filter (fun i => k i = -1) := hN1def ▸ hy
        have hyI : y ∈ I := (Finset.mem_filter.mp hy').1
        have hyk : k y = -1 := (Finset.mem_filter.mp hy').2
        have hxy : x ≠ y := by
          intro h
          rw [h] at hxk
          omega
        have hx0 : 0 ≤ j x := by
          have h := (hb x hxI).2.2
          rw [hxk] at h
          linarith
        have hx15 : j x ≤ 15 := (abs_le.mp (hb x hxI).2.1).2
        have hy0 : j y ≤ 0 := by
          have h := (hb y hyI).2.2
          rw [hyk] at h
          linarith
        have hy15 : -15 ≤ j y := (abs_le.mp (hb y hyI).2.1).1
        refine ⟨{x, y}, ?_, ?_, ?_, ?_, ?_⟩
        · intro z hz
          rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz <;> rw [hz] <;> assumption
        · exact ⟨x, Finset.mem_insert_self x _⟩
        · rw [Finset.card_pair hxy]
          norm_num
        · rw [Finset.sum_pair hxy, hxk, hyk]
          norm_num
        · rw [Finset.sum_pair hxy, abs_le]
          constructor <;> omega

private lemma atoms_partition (I : Finset ℕ) (k j : ℕ → ℤ)
    (hb : ∀ i ∈ I, |k i| ≤ 2 ∧ |j i| ≤ 15 ∧ 0 ≤ k i * j i)
    (hsum : ∑ i ∈ I, k i = 0) :
    ∃ P : Finset (Finset ℕ), P.biUnion id = I ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
      ∀ A ∈ P, A.Nonempty ∧ A.card ≤ 3 ∧ (∑ i ∈ A, k i) = 0 ∧ |∑ i ∈ A, j i| ≤ 30 := by
  classical
  have main : ∀ n, ∀ I : Finset ℕ, I.card = n →
      (∀ i ∈ I, |k i| ≤ 2 ∧ |j i| ≤ 15 ∧ 0 ≤ k i * j i) →
      (∑ i ∈ I, k i) = 0 →
      ∃ P : Finset (Finset ℕ), P.biUnion id = I ∧
        (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
        ∀ A ∈ P, A.Nonempty ∧ A.card ≤ 3 ∧ (∑ i ∈ A, k i) = 0 ∧ |∑ i ∈ A, j i| ≤ 30 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro I hcard hbI hsumI
      by_cases hI : I.Nonempty
      · obtain ⟨A, hAI, hAne, hA3, hAk, hAj⟩ := atom_exists I k j hI hbI hsumI
        set J : Finset ℕ := I \ A with hJdef
        have hJsub : J ⊆ I := by rw [hJdef]; exact Finset.sdiff_subset
        have hcardJ : J.card < n := by
          have hcs : J.card = I.card - (A ∩ I).card := by
            rw [hJdef]
            exact Finset.card_sdiff
          rw [Finset.inter_eq_left.mpr hAI] at hcs
          have hApos : 0 < A.card := Finset.card_pos.mpr hAne
          have hIpos : 0 < I.card := Finset.card_pos.mpr hI
          have hAle : A.card ≤ I.card := Finset.card_le_card hAI
          omega
        have hbJ : ∀ i ∈ J, |k i| ≤ 2 ∧ |j i| ≤ 15 ∧ 0 ≤ k i * j i := by
          intro i hi
          exact hbI i (hJsub hi)
        have hsumJ : ∑ i ∈ J, k i = 0 := by
          have hs := Finset.sum_sdiff hAI (f := k)
          rw [← hJdef] at hs
          rw [hsumI, hAk] at hs
          linarith
        obtain ⟨P', hP'union, hP'disj, hP'good⟩ :=
          ih J.card hcardJ J rfl hbJ hsumJ
        have hAnotmem : A ∉ P' := by
          intro hAP'
          obtain ⟨x, hxA⟩ := hAne
          have hxJ : x ∈ J := by
            rw [← hP'union]
            exact Finset.mem_biUnion.mpr ⟨A, hAP', hxA⟩
          exact (Finset.mem_sdiff.mp hxJ).2 hxA
        have hunion : (insert A P').biUnion id = I := by
          rw [Finset.biUnion_insert, hP'union]
          have h1 : id A = A := rfl
          rw [h1, Finset.union_comm]
          exact Finset.sdiff_union_of_subset hAI
        have hdisjAtom : ∀ C ∈ P', Disjoint A C := by
          intro C hC
          rw [Finset.disjoint_left]
          intro x hxA hxC
          have hxJ : x ∈ J := by
            rw [← hP'union]
            exact Finset.mem_biUnion.mpr ⟨C, hC, hxC⟩
          exact (Finset.mem_sdiff.mp hxJ).2 hxA
        have hdisj : ∀ B ∈ insert A P', ∀ C ∈ insert A P', B ≠ C → Disjoint B C := by
          intro B hB C hC hBC
          rw [Finset.mem_insert] at hB hC
          rcases hB with rfl | hBP'
          · rcases hC with rfl | hCP'
            · exact absurd rfl hBC
            · exact hdisjAtom C hCP'
          · rcases hC with rfl | hCP'
            · exact (hdisjAtom B hBP').symm
            · exact hP'disj B hBP' C hCP' hBC
        have hgood : ∀ B ∈ insert A P',
            B.Nonempty ∧ B.card ≤ 3 ∧ (∑ i ∈ B, k i) = 0 ∧ |∑ i ∈ B, j i| ≤ 30 := by
          intro B hB
          rw [Finset.mem_insert] at hB
          rcases hB with rfl | hBP'
          · exact ⟨hAne, hA3, hAk, hAj⟩
          · exact hP'good B hBP'
        exact ⟨insert A P', hunion, hdisj, hgood⟩
      · have hIempty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
        refine ⟨∅, ?_, ?_, ?_⟩
        · rw [hIempty]; simp
        · intro B hB; simp at hB
        · intro B hB; simp at hB
  exact main I.card I rfl hb hsum

private lemma minimal_zero_sum_card_le {α : Type*} [DecidableEq α]
    (T : Finset α) (w : α → ℤ) (M : ℕ) (hM : 0 < M)
    (hsum : ∑ x ∈ T, w x = 0)
    (hnz : ∀ x ∈ T, w x ≠ 0)
    (hbd : ∀ x ∈ T, |w x| ≤ (M : ℤ))
    (hmin : ∀ U ⊂ T, U.Nonempty → ∑ x ∈ U, w x ≠ 0) :
    T.card ≤ 2 * M := by
  classical
  by_cases hTne : T.Nonempty
  swap
  · have hT : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTne
    rw [hT]
    simp
  have hpos : ∃ x ∈ T, 0 < w x := by
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := hTne
    have hxl : w x < 0 := lt_of_le_of_ne (h x hx) (hnz x hx)
    have hrest : ∑ y ∈ T.erase x, w y ≤ 0 := by
      apply Finset.sum_nonpos
      intro y hy
      exact h y (Finset.mem_of_mem_erase hy)
    have hsplit : w x + ∑ y ∈ T.erase x, w y = ∑ y ∈ T, w y :=
      Finset.add_sum_erase T w hx
    linarith
  obtain ⟨x1, hx1T, hx1w⟩ := hpos
  have hx1M : w x1 ≤ (M : ℤ) := by
    have h := hbd x1 hx1T
    rw [abs_le] at h
    linarith
  let step : Finset α → Finset α := fun A =>
    if h : ∃ x ∈ T \ A, ((0 : ℤ) < ∑ y ∈ A, w y ∧ w x < 0) ∨ ((∑ y ∈ A, w y) < 0 ∧ 0 < w x) then
      insert (Classical.choose h) A
    else A
  let Aseq : ℕ → Finset α := fun t => Nat.rec ({x1} : Finset α) (fun _ prev => step prev) t
  let s : ℕ → ℤ := fun t => ∑ x ∈ Aseq t, w x
  have hAseq0 : Aseq 0 = {x1} := rfl
  have hs0 : s 0 = w x1 := by
    simp only [s, hAseq0, Finset.sum_singleton]
  have hmain : ∀ t, t < T.card → Aseq t ⊆ T ∧ (Aseq t).card = t + 1 ∧
      (t + 1 < T.card → s t ≠ 0 ∧ (t = 0 → 1 ≤ s t ∧ s t ≤ (M : ℤ)) ∧
        (1 ≤ t → 1 - (M : ℤ) ≤ s t ∧ s t ≤ (M : ℤ) - 1)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rw [hAseq0, Finset.mem_singleton] at hx
        rw [hx]
        exact hx1T
      · rw [hAseq0]
        simp
      · intro _
        refine ⟨?_, ?_, ?_⟩
        · rw [hs0]; linarith
        · intro _
          rw [hs0]
          exact ⟨by omega, hx1M⟩
        · intro h1
          omega
    | succ t ih =>
      intro ht
      obtain ⟨hAsub, hAcard, hArest⟩ := ih (by omega)
      have hstnz : s t ≠ 0 := (hArest ht).1
      have hsumdiff : ∑ x ∈ T \ Aseq t, w x = -s t := by
        have h := Finset.sum_sdiff hAsub (f := w)
        rw [hsum] at h
        linarith
      have hex : ∃ x ∈ T \ Aseq t, ((0 : ℤ) < s t ∧ w x < 0) ∨ (s t < 0 ∧ 0 < w x) := by
        rcases lt_or_gt_of_ne hstnz with hlt | hgt
        · have hpossum : (0 : ℤ) < ∑ x ∈ T \ Aseq t, w x := by linarith
          have h1 : ∑ x ∈ T \ Aseq t, (fun _ => (0 : ℤ)) x < ∑ x ∈ T \ Aseq t, w x := by
            simpa using hpossum
          obtain ⟨x, hxmem, hxw⟩ :=
            Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℤ)) (g := w) h1
          exact ⟨x, hxmem, Or.inr ⟨hlt, hxw⟩⟩
        · have hnegsum : ∑ x ∈ T \ Aseq t, w x < 0 := by linarith
          have h1 : ∑ x ∈ T \ Aseq t, w x < ∑ x ∈ T \ Aseq t, (fun _ => (0 : ℤ)) x := by
            simpa using hnegsum
          obtain ⟨x, hxmem, hxw⟩ := Finset.exists_lt_of_sum_lt (f := w) (g := fun _ => (0 : ℤ)) h1
          exact ⟨x, hxmem, Or.inl ⟨hgt, hxw⟩⟩
      let xstar := Classical.choose hex
      have hxstar_mem : xstar ∈ T \ Aseq t := (Classical.choose_spec hex).1
      have hxstar_disj : ((0 : ℤ) < s t ∧ w xstar < 0) ∨ (s t < 0 ∧ 0 < w xstar) :=
        (Classical.choose_spec hex).2
      have hxstar_T : xstar ∈ T := (Finset.mem_sdiff.mp hxstar_mem).1
      have hxstar_notA : xstar ∉ Aseq t := (Finset.mem_sdiff.mp hxstar_mem).2
      have hstep : Aseq (t+1) = insert xstar (Aseq t) := by
        have h1 : Aseq (t+1) = step (Aseq t) := rfl
        rw [h1]
        show step (Aseq t) = insert xstar (Aseq t)
        dsimp only [step]
        rw [dif_pos hex]
      have hsubsucc : Aseq (t+1) ⊆ T := by
        rw [hstep]
        intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact hxstar_T
        · exact hAsub hx
      have hcardsucc : (Aseq (t+1)).card = t + 1 + 1 := by
        rw [hstep, Finset.card_insert_of_notMem hxstar_notA, hAcard]
      have hssucc : s (t+1) = s t + w xstar := by
        show ∑ x ∈ Aseq (t+1), w x = s t + w xstar
        rw [hstep, Finset.sum_insert hxstar_notA, add_comm]
      refine ⟨hsubsucc, hcardsucc, ?_⟩
      intro ht2
      have hproper : Aseq (t+1) ⊂ T := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hsubsucc, ?_⟩
        intro hEq
        have hc := hcardsucc
        rw [hEq] at hc
        omega
      have hne1 : (Aseq (t+1)).Nonempty := by
        apply Finset.card_pos.mp
        omega
      have hsucc_nz : s (t+1) ≠ 0 := hmin (Aseq (t+1)) hproper hne1
      refine ⟨hsucc_nz, ?_, ?_⟩
      · intro h; omega
      · intro _
        have hst_upper : s t ≤ (M : ℤ) := by
          by_cases ht0 : t = 0
          · subst ht0
            rw [hs0]
            exact hx1M
          · have h := (hArest ht).2.2 (by omega)
            linarith
        have hxstar_abs : |w xstar| ≤ (M : ℤ) := hbd xstar hxstar_T
        rw [hssucc]
        rcases hxstar_disj with ⟨hstpos, hwxneg⟩ | ⟨hstneg, hwxpos⟩
        · have hwxle : w xstar ≤ -1 := by omega
          have hwxge : -(M : ℤ) ≤ w xstar := (abs_le.mp hxstar_abs).1
          omega
        · have hstlow : 1 - (M : ℤ) ≤ s t := by
            by_cases ht0 : t = 0
            · subst ht0
              rw [hs0] at hstneg
              linarith
            · exact (hArest ht).2.2 (by omega) |>.1
          have hwxle : w xstar ≤ (M : ℤ) := (abs_le.mp hxstar_abs).2
          have hwxge : 1 ≤ w xstar := by omega
          omega
  have hnpos : 0 < T.card := Finset.card_pos.mpr hTne
  have hlast_sub : Aseq (T.card - 1) ⊆ T := (hmain (T.card - 1) (by omega)).1
  have hlast_card : (Aseq (T.card - 1)).card = T.card := by
    have h := (hmain (T.card - 1) (by omega)).2.1
    omega
  have hlast_eq : Aseq (T.card - 1) = T :=
    Finset.eq_of_subset_of_card_le hlast_sub (by omega)
  have hlast_s : s (T.card - 1) = 0 := by
    show ∑ x ∈ Aseq (T.card - 1), w x = 0
    rw [hlast_eq]
    exact hsum
  have hstep_sub : ∀ t, Aseq t ⊆ Aseq (t+1) := by
    intro t
    have h1 : Aseq (t+1) = step (Aseq t) := rfl
    rw [h1]
    show Aseq t ⊆ step (Aseq t)
    dsimp only [step]
    split
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _
  have hmono : ∀ j : ℕ, ∀ i : ℕ, i ≤ j → Aseq i ⊆ Aseq j := by
    intro j
    induction j with
    | zero =>
      intro i hij
      have hi0 : i = 0 := by omega
      subst hi0
      exact Finset.Subset.refl _
    | succ j ih =>
      intro i hij
      rcases eq_or_lt_of_le hij with hEq | hlt
      · rw [hEq]
      · exact Finset.Subset.trans (ih i (by omega)) (hstep_sub j)
  have hsep : ∀ i j : ℕ, i < j → j < T.card → s i ≠ s j := by
    intro i j hij hj hsij
    have hi : i < T.card := by omega
    have hsubij : Aseq i ⊆ Aseq j := hmono j i (le_of_lt hij)
    have hsumdiff : ∑ x ∈ Aseq j \ Aseq i, w x = 0 := by
      have h := Finset.sum_sdiff hsubij (f := w)
      have hsij' : (∑ x ∈ Aseq i, w x) = (∑ x ∈ Aseq j, w x) := hsij
      linarith
    have hcardU : (Aseq j \ Aseq i).card = j - i := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsubij, (hmain j hj).2.1,
        (hmain i hi).2.1]
      omega
    have hneU : (Aseq j \ Aseq i).Nonempty := by
      apply Finset.card_pos.mp
      omega
    have hproper : Aseq j \ Aseq i ⊂ T := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨(Finset.sdiff_subset).trans (hmain j hj).1, ?_⟩
      intro hEq
      have hc := hcardU
      rw [hEq] at hc
      have hle : j - i ≤ j := Nat.sub_le j i
      omega
    exact hmin _ hproper hneU hsumdiff
  have hinj : Set.InjOn s (Finset.range T.card) := by
    intro i hi j hj hij
    by_contra hne
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hsep i j hlt hj hij
    · exact hsep j i hgt hi hij.symm
  have hall : ∀ t < T.card, s t ∈ Finset.Icc (1 - (M : ℤ)) (M : ℤ) := by
    intro t ht
    rw [Finset.mem_Icc]
    by_cases hlast : t = T.card - 1
    · subst hlast
      rw [hlast_s]
      have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast hM
      omega
    · have htlt : t + 1 < T.card := by omega
      have h1 := (hmain t ht).2.2 htlt
      by_cases ht0 : t = 0
      · subst ht0
        have := h1.2.1 rfl
        omega
      · have hge1 : 1 ≤ t := by omega
        have := h1.2.2 hge1
        omega
  have hcard_img : ((Finset.range T.card).image s).card = T.card := by
    rw [Finset.card_image_of_injOn hinj]
    simp
  have hsub_img : (Finset.range T.card).image s ⊆ Finset.Icc (1 - (M : ℤ)) (M : ℤ) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact hall t (Finset.mem_range.mp ht)
  calc T.card = ((Finset.range T.card).image s).card := hcard_img.symm
    _ ≤ (Finset.Icc (1 - (M : ℤ)) (M : ℤ)).card := Finset.card_le_card hsub_img
    _ = 2 * M := by
      have hle : 1 - (M : ℤ) ≤ (M : ℤ) + 1 := by omega
      have hci := Int.card_Icc_of_le (a := 1 - (M : ℤ)) (b := (M : ℤ)) hle
      have h2 : ((Finset.Icc (1 - (M : ℤ)) (M : ℤ)).card : ℤ) = ((2 * M : ℕ) : ℤ) := by
        rw [hci]
        push_cast
        ring
      exact_mod_cast h2

private lemma weighted_partition {α : Type*} [DecidableEq α]
    (S : Finset α) (w : α → ℤ) (M : ℕ) (hM : 0 < M)
    (hnz : ∀ x ∈ S, w x ≠ 0)
    (hbd : ∀ x ∈ S, |w x| ≤ (M : ℤ))
    (hsum : ∑ x ∈ S, w x = 0) :
    ∃ G : Finset (Finset α), G.biUnion id = S ∧
      (∀ B ∈ G, ∀ C ∈ G, B ≠ C → Disjoint B C) ∧
      ∀ B ∈ G, B.Nonempty ∧ B.card ≤ 2 * M ∧ (∑ x ∈ B, w x) = 0 := by
  classical
  have main : ∀ n, ∀ S : Finset α, S.card = n →
      (∀ x ∈ S, w x ≠ 0) → (∀ x ∈ S, |w x| ≤ (M : ℤ)) → (∑ x ∈ S, w x) = 0 →
      ∃ G : Finset (Finset α), G.biUnion id = S ∧
        (∀ B ∈ G, ∀ C ∈ G, B ≠ C → Disjoint B C) ∧
        ∀ B ∈ G, B.Nonempty ∧ B.card ≤ 2 * M ∧ (∑ x ∈ B, w x) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hcard hnzS hbdS hsumS
      by_cases hS : S.Nonempty
      · let K := S.powerset.filter (fun T => T.Nonempty ∧ ∑ x ∈ T, w x = 0)
        have hSK : S ∈ K := by
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.Subset.refl S, hS, hsumS⟩
        have hKne : K.Nonempty := ⟨S, hSK⟩
        obtain ⟨T, hTK, hmin⟩ := K.exists_min_image Finset.card hKne
        have hTK' : T ∈ K := hTK
        rw [Finset.mem_filter, Finset.mem_powerset] at hTK'
        obtain ⟨hTS, hTne, hTsum⟩ := hTK'
        have hmin' : ∀ U ⊂ T, U.Nonempty → ∑ x ∈ U, w x ≠ 0 := by
          intro U hU hUne h0
          have hUS : U ⊆ S := hU.1.trans hTS
          have hUK : U ∈ K := by
            rw [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨hUS, hUne, h0⟩
          have hle := hmin U hUK
          have hlt : U.card < T.card := Finset.card_lt_card hU
          omega
        have hTbd : ∀ x ∈ T, |w x| ≤ (M : ℤ) := fun x hx => hbdS x (hTS hx)
        have hTnz : ∀ x ∈ T, w x ≠ 0 := fun x hx => hnzS x (hTS hx)
        have hTsmall : T.card ≤ 2 * M :=
          minimal_zero_sum_card_le T w M hM hTsum hTnz hTbd hmin'
        set R : Finset α := S \ T with hRdef
        have hRsub : R ⊆ S := by rw [hRdef]; exact Finset.sdiff_subset
        have hRcard : R.card < n := by
          have hcs : R.card = S.card - (T ∩ S).card := by
            rw [hRdef]
            exact Finset.card_sdiff
          rw [Finset.inter_eq_left.mpr hTS] at hcs
          have hTpos : 0 < T.card := Finset.card_pos.mpr hTne
          have hSpos : 0 < S.card := Finset.card_pos.mpr hS
          have hle : T.card ≤ S.card := Finset.card_le_card hTS
          omega
        have hRnz : ∀ x ∈ R, w x ≠ 0 := fun x hx => hnzS x (hRsub hx)
        have hRbd : ∀ x ∈ R, |w x| ≤ (M : ℤ) := fun x hx => hbdS x (hRsub hx)
        have hRsum : ∑ x ∈ R, w x = 0 := by
          have h := Finset.sum_sdiff hTS (f := w)
          rw [← hRdef] at h
          rw [hsumS, hTsum] at h
          linarith
        obtain ⟨G', hG'union, hG'disj, hG'good⟩ := ih R.card hRcard R rfl hRnz hRbd hRsum
        have hTnotmem : T ∉ G' := by
          intro hTG'
          obtain ⟨x, hxT⟩ := hTne
          have hxR : x ∈ R := by
            rw [← hG'union]
            exact Finset.mem_biUnion.mpr ⟨T, hTG', hxT⟩
          exact (Finset.mem_sdiff.mp hxR).2 hxT
        have hunion : (insert T G').biUnion id = S := by
          rw [Finset.biUnion_insert, hG'union]
          have h1 : id T = T := rfl
          rw [h1, Finset.union_comm]
          exact Finset.sdiff_union_of_subset hTS
        have hdisjAtom : ∀ C ∈ G', Disjoint T C := by
          intro C hC
          rw [Finset.disjoint_left]
          intro x hxT hxC
          have hxR : x ∈ R := by
            rw [← hG'union]
            exact Finset.mem_biUnion.mpr ⟨C, hC, hxC⟩
          exact (Finset.mem_sdiff.mp hxR).2 hxT
        have hdisj : ∀ B ∈ insert T G', ∀ C ∈ insert T G', B ≠ C → Disjoint B C := by
          intro B hB C hC hBC
          rw [Finset.mem_insert] at hB hC
          rcases hB with rfl | hBP'
          · rcases hC with rfl | hCP'
            · exact absurd rfl hBC
            · exact hdisjAtom C hCP'
          · rcases hC with rfl | hCP'
            · exact (hdisjAtom B hBP').symm
            · exact hG'disj B hBP' C hCP' hBC
        have hgood : ∀ B ∈ insert T G',
            B.Nonempty ∧ B.card ≤ 2 * M ∧ (∑ x ∈ B, w x) = 0 := by
          intro B hB
          rw [Finset.mem_insert] at hB
          rcases hB with rfl | hBP'
          · exact ⟨hTne, hTsmall, hTsum⟩
          · exact hG'good B hBP'
        exact ⟨insert T G', hunion, hdisj, hgood⟩
      · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        refine ⟨∅, ?_, ?_, ?_⟩
        · rw [hSempty]; simp
        · intro B hB; simp at hB
        · intro B hB; simp at hB
  exact main S.card S rfl hnz hbd hsum

theorem Conjectures.Goldbach.Hpz71sPackets : ((by
  classical
  exact
    ∀ (I : Finset ℕ) (k j : ℕ → ℤ),
      I.Nonempty → (∀ i ∈ I, |k i| ≤ 2 ∧ |j i| ≤ 15 ∧ 0 ≤ k i * j i) →
      (∑ i ∈ I, k i) = 0 → (∑ i ∈ I, j i) = 0 →
      ∃ P : Finset (Finset ℕ), P.biUnion id = I ∧
        (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
        ∀ A ∈ P, A.Nonempty ∧ A.card ≤ 180 ∧
          (∑ i ∈ A, k i) = 0 ∧ (∑ i ∈ A, j i) = 0)) := by
  classical
  intro I k j hne hb hksum hjsum
  obtain ⟨P, hPunion, hPdisj, hPgood⟩ := atoms_partition I k j hb hksum
  let w : Finset ℕ → ℤ := fun a => ∑ i ∈ a, j i
  have hPpd : Set.PairwiseDisjoint (↑P) (id : Finset ℕ → Finset ℕ) := by
    intro a ha b hb hab
    exact hPdisj a ha b hb hab
  have hsumP : ∑ a ∈ P, w a = 0 := by
    have h := Finset.sum_biUnion (s := P) (t := id) (f := j) hPpd
    rw [hPunion] at h
    simp only [id] at h
    show ∑ a ∈ P, (∑ i ∈ a, j i) = 0
    rw [← h]
    exact hjsum
  set S : Finset (Finset ℕ) := P.filter (fun a => w a ≠ 0) with hSdef
  set Z : Finset (Finset ℕ) := P.filter (fun a => w a = 0) with hZdef
  have hSsub : S ⊆ P := by
    rw [hSdef]; exact Finset.filter_subset _ _
  have hZsub : Z ⊆ P := by
    rw [hZdef]; exact Finset.filter_subset _ _
  have hnzS : ∀ a ∈ S, w a ≠ 0 := by
    intro a ha
    rw [hSdef] at ha
    exact (Finset.mem_filter.mp ha).2
  have hZS : ∀ a ∈ Z, w a = 0 := by
    intro a ha
    rw [hZdef] at ha
    exact (Finset.mem_filter.mp ha).2
  have hSP : S ∪ Z = P := by
    ext a
    rw [hSdef, hZdef]
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro ha
      by_cases hw : w a = 0
      · exact Or.inr ⟨ha, hw⟩
      · exact Or.inl ⟨ha, hw⟩
  have hbdS : ∀ a ∈ S, |w a| ≤ (30 : ℤ) := by
    intro a ha
    exact (hPgood a (hSsub ha)).2.2.2
  have hsumS : ∑ a ∈ S, w a = 0 := by
    have h : ∑ a ∈ S, w a = ∑ a ∈ P, w a := by
      rw [hSdef, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a ha
      by_cases hw : w a = 0 <;> simp [hw]
    rw [h, hsumP]
  obtain ⟨G, hGunion, hGdisj, hGgood⟩ :=
    weighted_partition S w 30 (by norm_num) hnzS hbdS hsumS
  let f : Finset (Finset ℕ) → Finset ℕ := fun b => b.biUnion id
  have hGb : ∀ b ∈ G, b ⊆ S := by
    intro b hb a ha
    rw [← hGunion]
    exact Finset.mem_biUnion.mpr ⟨b, hb, ha⟩
  have hGbP : ∀ b ∈ G, b ⊆ P := fun b hb => (hGb b hb).trans hSsub
  have hU_ne : ∀ b ∈ G, (f b).Nonempty := by
    intro b hb
    obtain ⟨a, ha⟩ := (hGgood b hb).1
    obtain ⟨x, hx⟩ := (hPgood a (hGbP b hb ha)).1
    exact ⟨x, Finset.mem_biUnion.mpr ⟨a, ha, hx⟩⟩
  have hU_pd : ∀ b ∈ G, Set.PairwiseDisjoint (↑b : Set (Finset ℕ)) (id : Finset ℕ → Finset ℕ) := by
    intro b hb a ha a' ha' haa
    exact hPdisj a (hGbP b hb ha) a' (hGbP b hb ha') haa
  have hU_card : ∀ b ∈ G, (f b).card ≤ 180 := by
    intro b hb
    rw [show f b = b.biUnion id from rfl]
    rw [Finset.card_biUnion (hU_pd b hb)]
    calc ∑ a ∈ b, a.card ≤ ∑ a ∈ b, (3 : ℕ) :=
          Finset.sum_le_sum (fun a ha => (hPgood a (hGbP b hb ha)).2.1)
      _ = b.card * 3 := by simp
      _ ≤ 60 * 3 := Nat.mul_le_mul_right 3 (hGgood b hb).2.1
      _ = 180 := by norm_num
  have hU_k : ∀ b ∈ G, (∑ x ∈ f b, k x) = 0 := by
    intro b hb
    rw [show f b = b.biUnion id from rfl]
    rw [Finset.sum_biUnion (hU_pd b hb)]
    calc ∑ a ∈ b, ∑ i ∈ a, k i = ∑ a ∈ b, (0 : ℤ) :=
          Finset.sum_congr rfl (fun a ha => (hPgood a (hGbP b hb ha)).2.2.1)
      _ = 0 := by simp
  have hU_j : ∀ b ∈ G, (∑ x ∈ f b, j x) = 0 := by
    intro b hb
    rw [show f b = b.biUnion id from rfl]
    rw [Finset.sum_biUnion (hU_pd b hb)]
    exact (hGgood b hb).2.2
  set Q : Finset (Finset ℕ) := G.image f ∪ Z with hQdef
  have himg : (G.image f).biUnion id = S.biUnion id := by
    apply Finset.ext
    intro x
    simp only [Finset.mem_biUnion, Finset.mem_image, id]
    constructor
    · rintro ⟨B, ⟨b, hb, hfb⟩, hxB⟩
      rw [← hfb] at hxB
      change x ∈ b.biUnion id at hxB
      rw [Finset.mem_biUnion] at hxB
      obtain ⟨a, hab, hxa⟩ := hxB
      refine ⟨a, ?_, hxa⟩
      rw [← hGunion]
      exact Finset.mem_biUnion.mpr ⟨b, hb, hab⟩
    · rintro ⟨a, haS, hxa⟩
      rw [← hGunion, Finset.mem_biUnion] at haS
      obtain ⟨b, hb, hab⟩ := haS
      exact ⟨f b, ⟨b, hb, rfl⟩, Finset.mem_biUnion.mpr ⟨a, hab, hxa⟩⟩
  have hQunion : Q.biUnion id = I := by
    rw [hQdef]
    have hunion2 : (G.image f ∪ Z).biUnion id
        = (G.image f).biUnion id ∪ Z.biUnion id := by
      apply Finset.ext
      intro x
      simp only [Finset.mem_biUnion, Finset.mem_union, id]
      constructor
      · rintro ⟨B, hB | hB, hxB⟩
        · exact Or.inl ⟨B, hB, hxB⟩
        · exact Or.inr ⟨B, hB, hxB⟩
      · rintro (⟨B, hB, hxB⟩ | ⟨B, hB, hxB⟩)
        · exact ⟨B, Or.inl hB, hxB⟩
        · exact ⟨B, Or.inr hB, hxB⟩
    rw [hunion2, himg]
    have hSZ : S.biUnion id ∪ Z.biUnion id = P.biUnion id := by
      apply Finset.ext
      intro x
      simp only [Finset.mem_union, Finset.mem_biUnion, id]
      constructor
      · rintro (⟨a, ha, hxa⟩ | ⟨a, ha, hxa⟩)
        · exact ⟨a, hSsub ha, hxa⟩
        · exact ⟨a, hZsub ha, hxa⟩
      · rintro ⟨a, haP, hxa⟩
        have hPSZ : a ∈ S ∪ Z := by
          rw [hSP]
          exact haP
        rcases Finset.mem_union.mp hPSZ with hS | hZ
        · exact Or.inl ⟨a, hS, hxa⟩
        · exact Or.inr ⟨a, hZ, hxa⟩
    rw [hSZ, hPunion]
  have hQgood : ∀ A ∈ Q, A.Nonempty ∧ A.card ≤ 180 ∧
      (∑ i ∈ A, k i) = 0 ∧ (∑ i ∈ A, j i) = 0 := by
    intro A hA
    rw [hQdef, Finset.mem_union, Finset.mem_image] at hA
    rcases hA with ⟨b, hbG, hfb⟩ | hAZ
    · rw [← hfb]
      exact ⟨hU_ne b hbG, hU_card b hbG, hU_k b hbG, hU_j b hbG⟩
    · have hAP : A ∈ P := hZsub hAZ
      have hw0 : w A = 0 := hZS A hAZ
      have hg := hPgood A hAP
      refine ⟨hg.1, ?_, hg.2.2.1, ?_⟩
      · have : A.card ≤ 3 := hg.2.1
        omega
      · show ∑ i ∈ A, j i = 0
        exact hw0
  have hQdisj : ∀ A ∈ Q, ∀ B ∈ Q, A ≠ B → Disjoint A B := by
    intro A hA B hB hAB
    rw [hQdef, Finset.mem_union, Finset.mem_image] at hA hB
    rcases hA with ⟨b, hbG, hAb⟩ | hAZ
    · rw [← hAb] at hAB ⊢
      rcases hB with ⟨b', hb'G, hBb'⟩ | hBZ
      · rw [← hBb'] at hAB ⊢
        have hbb' : b ≠ b' := by
          intro h
          exact hAB (by rw [h])
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_biUnion] at hx1 hx2
        obtain ⟨a1, ha1b, hxa1⟩ := hx1
        obtain ⟨a2, ha2b', hxa2⟩ := hx2
        have ha12 : a1 ≠ a2 := by
          intro h
          exact Finset.disjoint_left.mp (hGdisj b hbG b' hb'G hbb') ha1b (h ▸ ha2b')
        exact Finset.disjoint_left.mp
          (hPdisj a1 (hGbP b hbG ha1b) a2 (hGbP b' hb'G ha2b') ha12) hxa1 hxa2
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_biUnion] at hx1
        obtain ⟨a1, ha1b, hxa1⟩ := hx1
        have ha1S : a1 ∈ S := hGb b hbG ha1b
        have hwa1 : w a1 ≠ 0 := hnzS a1 ha1S
        have hwB : w B = 0 := hZS B hBZ
        have ha1B : a1 ≠ B := by
          intro h
          apply hwa1
          rw [h]
          exact hwB
        exact Finset.disjoint_left.mp
          (hPdisj a1 (hGbP b hbG ha1b) B (hZsub hBZ) ha1B) hxa1 hx2
    · rcases hB with ⟨b', hb'G, hBb'⟩ | hBZ
      · rw [← hBb']
        rw [Finset.disjoint_left]
        intro x hxA hx2
        rw [Finset.mem_biUnion] at hx2
        obtain ⟨a2, ha2b', hxa2⟩ := hx2
        have ha2S : a2 ∈ S := hGb b' hb'G ha2b'
        have hwa2 : w a2 ≠ 0 := hnzS a2 ha2S
        have hwA : w A = 0 := hZS A hAZ
        have ha2A : a2 ≠ A := by
          intro h
          apply hwa2
          rw [h]
          exact hwA
        exact Finset.disjoint_left.mp
          (hPdisj a2 (hGbP b' hb'G ha2b') A (hZsub hAZ) ha2A) hxa2 hxA
      · exact hPdisj A (hZsub hAZ) B (hZsub hBZ) hAB
  exact ⟨Q, hQunion, hQdisj, hQgood⟩
