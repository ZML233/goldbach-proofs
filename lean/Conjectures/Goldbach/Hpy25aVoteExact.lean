import Mathlib

private lemma sum_Bq_split (E : Finset ℕ) (x : ℕ → ℤ) (i q : ℕ) (hi : i ∈ E) :
    let D := E.filter (fun j => j ≠ i ∧ x j ≠ 0)
    let B := E.filter (fun j => i % q = j % q)
    let C := D.filter (fun j => i % q = j % q)
    (∑ j ∈ B, x j) = x i + (∑ j ∈ C, x j) ∧
    (∑ j ∈ B, (j : ℤ) * x j) = (i : ℤ) * x i + (∑ j ∈ C, (j : ℤ) * x j) := by
  classical
  intro D B C
  have hiB : i ∈ B := Finset.mem_filter.mpr ⟨hi, rfl⟩
  have hsub : C ⊆ B.erase i := by
    intro j hj
    have hjC := Finset.mem_filter.mp hj
    have hjD := Finset.mem_filter.mp hjC.1
    exact Finset.mem_erase.mpr ⟨hjD.2.1, Finset.mem_filter.mpr ⟨hjD.1, hjC.2⟩⟩
  have hzero : ∀ j ∈ B.erase i, j ∉ C → x j = 0 := by
    intro j hj hjnot
    have hje := Finset.mem_erase.mp hj
    have hjB := Finset.mem_filter.mp hje.2
    by_contra hxj
    apply hjnot
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hjB.1, hje.1, hxj⟩, hjB.2⟩
  constructor
  · rw [← Finset.add_sum_erase B x hiB]
    congr 1
    symm
    exact Finset.sum_subset hsub (fun j hj hnot => hzero j hj hnot)
  · rw [← Finset.add_sum_erase B (fun j => (j : ℤ) * x j) hiB]
    congr 1
    symm
    refine Finset.sum_subset hsub (fun j hj hnot => ?_)
    rw [hzero j hj hnot, mul_zero]

private lemma vote_ghost_bound
    (E Q F : Finset ℕ) (r : ℕ) (x : ℕ → ℤ) (i : ℕ) (v : ℤ) (a b : ℕ → ℤ)
    (hi : i ∈ E) (hFQ : F ⊆ Q)
    (hr : ∀ j ∈ E.filter (fun j => j ≠ i ∧ x j ≠ 0),
      (Q.filter (fun q => i % q = j % q)).card ≤ r)
    (hab : ∀ q ∈ Q \ F,
      a q = (∑ j ∈ E.filter (fun j => i % q = j % q), x j) ∧
      b q = (∑ j ∈ E.filter (fun j => i % q = j % q), (j : ℤ) * x j))
    (hv_ne : v ≠ x i) :
    2 * (Q.filter (fun q => a q = v ∧ b q = (i : ℤ) * v)).card ≤
      r * (E.filter (fun j => j ≠ i ∧ x j ≠ 0)).card + 2 * F.card := by
  classical
  let D := E.filter (fun j => j ≠ i ∧ x j ≠ 0)
  let V := Q.filter (fun q => a q = v ∧ b q = (i : ℤ) * v)
  let W := V \ F
  let C := fun q : ℕ => D.filter (fun j => i % q = j % q)
  have hge2 : ∀ q ∈ W, 2 ≤ (C q).card := by
    intro q hq
    have hqV : q ∈ V := (Finset.mem_sdiff.mp hq).1
    have hqnotF : q ∉ F := (Finset.mem_sdiff.mp hq).2
    have hqQ : q ∈ Q := (Finset.mem_filter.mp hqV).1
    have hv_eq : a q = v ∧ b q = (i : ℤ) * v := (Finset.mem_filter.mp hqV).2
    have hclean := hab q (Finset.mem_sdiff.mpr ⟨hqQ, hqnotF⟩)
    have hsplit := sum_Bq_split E x i q hi
    have ha_eq : v = x i + ∑ j ∈ C q, x j := by
      rw [← hv_eq.1, hclean.1]
      exact hsplit.1
    have hb_eq : (i : ℤ) * v = (i : ℤ) * x i + ∑ j ∈ C q, (j : ℤ) * x j := by
      rw [← hv_eq.2, hclean.2]
      exact hsplit.2
    by_contra hlt
    have h01 : (C q).card = 0 ∨ (C q).card = 1 := by omega
    rcases h01 with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty, add_zero] at ha_eq
      exact hv_ne ha_eq
    · rcases Finset.card_eq_one.mp h1 with ⟨j, hj⟩
      have hj_mem : j ∈ C q := by
        rw [hj]
        exact Finset.mem_singleton_self j
      have hjD := (Finset.mem_filter.mp hj_mem).1
      have hj_ne : j ≠ i := (Finset.mem_filter.mp hjD).2.1
      have hxj_ne : x j ≠ 0 := (Finset.mem_filter.mp hjD).2.2
      rw [hj, Finset.sum_singleton] at ha_eq hb_eq
      have hmul : ((j : ℤ) - (i : ℤ)) * x j = 0 := by
        calc ((j : ℤ) - (i : ℤ)) * x j
            = ((i : ℤ) * x i + (j : ℤ) * x j) - (i : ℤ) * (x i + x j) := by ring
          _ = (i : ℤ) * v - (i : ℤ) * v := by rw [← hb_eq, ← ha_eq]
          _ = 0 := sub_self _
      rcases mul_eq_zero.mp hmul with hji | hxj0
      · have hij_int : (j : ℤ) = (i : ℤ) := sub_eq_zero.mp hji
        exact hj_ne (Int.ofNat.inj hij_int)
      · exact hxj_ne hxj0
  have hdouble : 2 * W.card ≤ r * D.card := by
    calc 2 * W.card
        = ∑ _q ∈ W, 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ W, (C q).card := Finset.sum_le_sum hge2
      _ = ∑ q ∈ W, ∑ j ∈ D, if i % q = j % q then 1 else 0 := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.card_filter]
      _ = ∑ j ∈ D, ∑ q ∈ W, if i % q = j % q then 1 else 0 := Finset.sum_comm
      _ = ∑ j ∈ D, (W.filter (fun q => i % q = j % q)).card := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.card_filter]
      _ ≤ ∑ j ∈ D, r := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hsubWQ : W.filter (fun q => i % q = j % q) ⊆
                Q.filter (fun q => i % q = j % q) := by
              intro q hq
              have hq1 := Finset.mem_filter.mp hq
              have hqV := (Finset.mem_sdiff.mp hq1.1).1
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqV).1, hq1.2⟩
            exact (Finset.card_le_card hsubWQ).trans (hr j hj)
      _ = r * D.card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hVW : V ⊆ W ∪ F := by
    intro q hq
    by_cases hqF : q ∈ F
    · exact Finset.mem_union_right _ hqF
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq, hqF⟩)
  have hVcard : V.card ≤ W.card + F.card :=
    (Finset.card_le_card hVW).trans (Finset.card_union_le W F)
  have _ := hFQ
  change 2 * V.card ≤ r * D.card + 2 * F.card
  omega

theorem Conjectures.Goldbach.Hpy25aVoteExact : (by
  classical
  exact
    ∀ (E Q F : Finset ℕ) (r : ℕ) (x : ℕ → ℤ) (i : ℕ) (v : ℤ)
        (a b : ℕ → ℤ),
      i ∈ E → v ≠ 0 → F ⊆ Q →
      let D := E.filter (fun j => j ≠ i ∧ x j ≠ 0)
      let B := fun q => E.filter (fun j => i % q = j % q)
      let V := Q.filter (fun q => a q = v ∧ b q = (i : ℤ) * v)
      (∀ j ∈ D, (Q.filter (fun q => i % q = j % q)).card ≤ r) →
      (∀ q ∈ Q \ F, a q = (∑ j ∈ B q, x j) ∧ b q = (∑ j ∈ B q, (j : ℤ) * x j)) →
      ∀ s f : ℕ, (E.filter (fun j => x j ≠ 0)).card ≤ s → F.card ≤ f →
      3*r*s + 4*f < 2*Q.card →
      (v = x i ↔ r*s + 2*f < 2*V.card)) := by
  classical
  intro E Q F r x i v a b hi _hv hFQ D B V hr hab s f hs hf hQlarge
  have hDs : D.card ≤ s := by
    refine (Finset.card_le_card ?_).trans hs
    intro j hj
    have hjD := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hjD.1, hjD.2.2⟩
  constructor
  · intro hv_eq
    let Bad := D.biUnion (fun j => Q.filter (fun q => i % q = j % q))
    have hBad : Bad.card ≤ r * s := by
      calc Bad.card
          ≤ ∑ j ∈ D, (Q.filter (fun q => i % q = j % q)).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ D, r := Finset.sum_le_sum hr
        _ = D.card * r := by rw [Finset.sum_const, smul_eq_mul]
        _ = r * D.card := mul_comm _ _
        _ ≤ r * s := Nat.mul_le_mul_left r hDs
    let Clean := (Q \ F) \ Bad
    have hCleanV : Clean ⊆ V := by
      intro q hq
      have hq1 := Finset.mem_sdiff.mp hq
      have hqQF : q ∈ Q \ F := hq1.1
      have hqnotBad : q ∉ Bad := hq1.2
      have hqQ : q ∈ Q := (Finset.mem_sdiff.mp hqQF).1
      have hclean := hab q hqQF
      have hsplit := sum_Bq_split E x i q hi
      have hCempty : D.filter (fun j => i % q = j % q) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have hjC := Finset.mem_filter.mp hj
        apply hqnotBad
        exact Finset.mem_biUnion.mpr ⟨j, hjC.1, Finset.mem_filter.mpr ⟨hqQ, hjC.2⟩⟩
      refine Finset.mem_filter.mpr ⟨hqQ, ?_, ?_⟩
      · rw [hclean.1, hsplit.1, hCempty, Finset.sum_empty, add_zero, hv_eq]
      · rw [hclean.2, hsplit.2, hCempty, Finset.sum_empty, add_zero, hv_eq]
    have hQcov : Q ⊆ (Clean ∪ F) ∪ Bad := by
      intro q hq
      by_cases hqBad : q ∈ Bad
      · exact Finset.mem_union_right _ hqBad
      · by_cases hqF : q ∈ F
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hqF)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hq, hqF⟩, hqBad⟩))
    have hQle : Q.card ≤ V.card + f + r * s := by
      calc Q.card
          ≤ ((Clean ∪ F) ∪ Bad).card := Finset.card_le_card hQcov
        _ ≤ (Clean ∪ F).card + Bad.card := Finset.card_union_le _ _
        _ ≤ Clean.card + F.card + Bad.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ V.card + f + r * s :=
            Nat.add_le_add (Nat.add_le_add (Finset.card_le_card hCleanV) hf) hBad
    have h3rs : 3 * r * s = 3 * (r * s) := Nat.mul_assoc 3 r s
    omega
  · intro hVlarge
    by_contra hv_ne
    have hg := vote_ghost_bound E Q F r x i v a b hi hFQ hr hab hv_ne
    change 2 * V.card ≤ r * D.card + 2 * F.card at hg
    have hDrs : r * D.card ≤ r * s := Nat.mul_le_mul_left r hDs
    omega
