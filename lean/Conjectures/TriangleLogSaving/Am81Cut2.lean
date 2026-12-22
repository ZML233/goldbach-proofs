import Mathlib

namespace Am81Cut2Aux

open scoped Classical

private noncomputable def IOf (Q : Set ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter (fun p => p ∈ Q)

private noncomputable def SOf (Q : Set ℕ) (n : ℕ) : Finset (Fin (n + 1) → Fin (n + 1)) :=
  (Finset.univ : Finset (Fin (n + 1) → Fin (n + 1))).filter
    (fun v => (∀ i, i.val ∉ IOf Q n → v i = 0) ∧ (∏ i, i.val ^ (v i).val) = n)

private lemma lt_pow_of_ge_two {q : ℕ} (hq : 2 ≤ q) (j : ℕ) : j < q ^ j :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hq j)

private lemma dvd_le_of_prod {k m : ℕ} (hm : 1 ≤ m) {v : Fin (k + 1) → Fin (k + 1)}
    (hprod : (∏ i, i.val ^ (v i).val) = m) (i : Fin (k + 1)) :
    i.val ^ (v i).val ∣ m := by
  rw [← hprod]
  exact Finset.dvd_prod_of_mem (fun x : Fin (k + 1) => x.val ^ (v x).val) (Finset.mem_univ i)

private lemma prod_erase_eq_of_eq {n m : ℕ} (hm : m ≤ n)
    (v : Fin (n + 1) → Fin (n + 1)) (w : Fin (m + 1) → Fin (m + 1))
    (qIdx : Fin (n + 1))
    (hv_hi : ∀ i : Fin (n + 1), i ≠ qIdx → m < i.val → (v i).val = 0)
    (hvw : ∀ k : Fin (m + 1), k.val ≠ qIdx.val → (w k).val = (v ⟨k.val, by omega⟩).val)
    (hwq : ∀ k : Fin (m + 1), k.val = qIdx.val → (w k).val = 0) :
    (∏ i ∈ Finset.univ.erase qIdx, i.val ^ (v i).val) =
      ∏ k : Fin (m + 1), k.val ^ (w k).val := by
  let S1 := (Finset.univ : Finset (Fin (n + 1))).filter (fun i => i ≠ qIdx ∧ i.val ≤ m)
  let S2 := (Finset.univ : Finset (Fin (m + 1))).filter (fun k => k.val ≠ qIdx.val)
  have h1 : (∏ i ∈ Finset.univ.erase qIdx, i.val ^ (v i).val) =
      ∏ i ∈ S1, i.val ^ (v i).val := by
    symm
    apply Finset.prod_subset
    · intro i hi
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_erase.mpr ⟨hi.1, Finset.mem_univ i⟩
    · intro i hi hni
      have hne : i ≠ qIdx := (Finset.mem_erase.mp hi).1
      have hgt : m < i.val := by
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hni
        omega
      rw [hv_hi i hne hgt, pow_zero]
  have h2 : (∏ k : Fin (m + 1), k.val ^ (w k).val) =
      ∏ k ∈ S2, k.val ^ (w k).val := by
    symm
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro k _ hnk
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hnk
    push_neg at hnk
    rw [hwq k hnk, pow_zero]
  rw [h1, h2]
  refine Finset.prod_bij (fun i hi => ⟨i.val, by
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
    intro heq
    exact hi.1 (Fin.ext heq)
  · intro i₁ _ i₂ _ heq
    exact Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) heq)
  · intro k hk
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨⟨k.val, by omega⟩, ?_, Fin.ext rfl⟩
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hk (congrArg Fin.val h), by omega⟩
  · intro i hi
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hne : i.val ≠ qIdx.val := fun h => hi.1 (Fin.ext h)
    have hEq := hvw ⟨i.val, by omega⟩ hne
    dsimp only at hEq ⊢
    rw [hEq]

private lemma card_insert_eq (P : Set ℕ) (q : ℕ) (hP : ∀ p ∈ P, 2 ≤ p)
    (hq : 2 ≤ q) (hqP : q ∉ P) (n : ℕ) (hn : 1 ≤ n) :
    (SOf (insert q P) n).card =
      ∑ j ∈ Finset.range (n + 1), if q ^ j ∣ n then (SOf P (n / q ^ j)).card else 0 := by
  by_cases hqn : q ≤ n
  · let qIdx : Fin (n + 1) := ⟨q, by omega⟩
    have hpart : (SOf (insert q P) n).card =
        ∑ j ∈ Finset.range (n + 1), ((SOf (insert q P) n).filter (fun v => (v qIdx).val = j)).card := by
      have hmaps : ∀ v ∈ SOf (insert q P) n, (v qIdx).val ∈ Finset.range (n + 1) := by
        intro v _
        exact Finset.mem_range.mpr (v qIdx).isLt
      exact Finset.card_eq_sum_card_fiberwise hmaps
    rw [hpart]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j < n + 1 := Finset.mem_range.mp hj
    by_cases hd : q ^ j ∣ n
    · rw [if_pos hd]
      set m := n / q ^ j
      have hmq : m * q ^ j = n := Nat.div_mul_cancel hd
      have hm_pos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with hm0 | hmp
        · rw [hm0, zero_mul] at hmq; omega
        · exact hmp
      have hmn : m ≤ n := Nat.div_le_self n (q ^ j)
      have htoW_lt : ∀ v ∈ (SOf (insert q P) n).filter (fun v => (v qIdx).val = j),
          ∀ i : Fin (n + 1), i ≠ qIdx → (v i).val ≠ 0 →
            i.val ∈ IOf P m ∧ (v i).val ≤ m := by
        intro v hv i hne hvi
        simp only [Finset.mem_filter, SOf, Finset.mem_univ, true_and] at hv
        rcases hv with ⟨⟨hsupp, hprod⟩, hvq⟩
        have hiI' : i.val ∈ IOf (insert q P) n := by
          by_contra hni
          exact hvi (congrArg Fin.val (hsupp i hni))
        have hiP : i.val ∈ P ∧ 2 ≤ i.val := by
          simp only [IOf, Finset.mem_filter, Finset.mem_Icc] at hiI'
          rcases hiI'.2 with rfl | hmem
          · exact False.elim (hne (Fin.ext rfl))
          · exact ⟨hmem, hiI'.1.1⟩
        have hsplit : (∏ x ∈ Finset.univ.erase qIdx, x.val ^ (v x).val) * q ^ j = n := by
          have hmul := Finset.mul_prod_erase Finset.univ (fun x : Fin (n + 1) => x.val ^ (v x).val) (Finset.mem_univ qIdx)
          rw [hvq] at hmul
          simpa [qIdx, mul_comm] using hmul.trans hprod
        have hprod_m : (∏ x ∈ Finset.univ.erase qIdx, x.val ^ (v x).val) = m := by
          have hqp : 0 < q ^ j := pow_pos (by omega) j
          exact Nat.eq_of_mul_eq_mul_right hqp (hsplit.trans hmq.symm)
        have hdvd : i.val ^ (v i).val ∣ m := by
          rw [← hprod_m]
          exact Finset.dvd_prod_of_mem (fun x : Fin (n + 1) => x.val ^ (v x).val)
            (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
        have hpow_le : i.val ^ (v i).val ≤ m := Nat.le_of_dvd (by omega) hdvd
        have hi_le : i.val ≤ m := (Nat.le_self_pow hvi i.val).trans hpow_le
        have hvi_le : (v i).val ≤ m := (lt_pow_of_ge_two hiP.2 (v i).val).le.trans hpow_le
        exact ⟨by simp only [IOf, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hiP.2, hi_le⟩, hiP.1⟩, hvi_le⟩
      refine Finset.card_bij
        (fun v _ => fun k : Fin (m + 1) =>
          if k.val = q then (0 : Fin (m + 1))
          else if hlt : (v ⟨k.val, by omega⟩).val < m + 1 then ⟨(v ⟨k.val, by omega⟩).val, hlt⟩
          else 0) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, SOf, Finset.mem_univ, true_and] at hv ⊢
        rcases hv with ⟨⟨hsupp, hprod⟩, hvq⟩
        have hhv : v ∈ (SOf (insert q P) n).filter (fun v => (v qIdx).val = j) := by
          simp only [Finset.mem_filter, SOf, Finset.mem_univ, true_and]
          exact ⟨⟨hsupp, hprod⟩, hvq⟩
        constructor
        · intro k hk
          by_cases hkq : k.val = q
          · simp [hkq]
          · simp only [hkq, ↓reduceIte]
            by_cases h0 : (v ⟨k.val, by omega⟩).val = 0
            · split_ifs
              · exact Fin.ext h0
              · rfl
            · have hb := htoW_lt v hhv ⟨k.val, by omega⟩ (fun h => hkq (congrArg Fin.val h)) h0
              exact False.elim (hk hb.1)
        · have hsplit : (∏ x ∈ Finset.univ.erase qIdx, x.val ^ (v x).val) * q ^ j = n := by
            have hmul := Finset.mul_prod_erase Finset.univ (fun x : Fin (n + 1) => x.val ^ (v x).val) (Finset.mem_univ qIdx)
            rw [hvq] at hmul
            simpa [qIdx, mul_comm] using hmul.trans hprod
          have hprod_m : (∏ x ∈ Finset.univ.erase qIdx, x.val ^ (v x).val) = m :=
            Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) j) (hsplit.trans hmq.symm)
          trans (∏ x ∈ Finset.univ.erase qIdx, x.val ^ (v x).val)
          · symm
            apply prod_erase_eq_of_eq hmn v _ qIdx
            · intro i hne hgt
              by_contra h0
              have hb := htoW_lt v hhv i hne h0
              simp only [IOf, Finset.mem_filter, Finset.mem_Icc] at hb
              omega
            · intro k hkq
              have hkq' : k.val ≠ q := hkq
              simp only [hkq', ↓reduceIte]
              by_cases h0 : (v ⟨k.val, by omega⟩).val = 0
              · split_ifs <;> simp [h0]
              · have hb := htoW_lt v hhv ⟨k.val, by omega⟩ (fun h => hkq' (congrArg Fin.val h)) h0
                have hlt : (v ⟨k.val, by omega⟩).val < m + 1 := by omega
                simp [hlt]
            · intro k hkq
              have hkq' : k.val = q := hkq
              simp [hkq']
          · exact hprod_m
      · intro v₁ hv₁ v₂ hv₂ heq
        funext i
        by_cases hiq : i = qIdx
        · subst hiq
          have h1 := (Finset.mem_filter.mp hv₁).2
          have h2 := (Finset.mem_filter.mp hv₂).2
          exact Fin.ext (h1.trans h2.symm)
        · by_cases him : i.val ≤ m
          · have hk := congrFun heq ⟨i.val, by omega⟩
            have hiq' : i.val ≠ q := fun h => hiq (Fin.ext h)
            dsimp only at hk
            simp only [hiq', ↓reduceIte] at hk
            have hlt1 : (v₁ i).val < m + 1 := by
              by_cases h0 : (v₁ i).val = 0
              · omega
              · exact Nat.lt_succ_of_le (htoW_lt v₁ hv₁ i hiq h0).2
            have hlt2 : (v₂ i).val < m + 1 := by
              by_cases h0 : (v₂ i).val = 0
              · omega
              · exact Nat.lt_succ_of_le (htoW_lt v₂ hv₂ i hiq h0).2
            simp only [hlt1, hlt2, ↓reduceDIte] at hk
            have hval : (v₁ ⟨i.val, by omega⟩).val = (v₂ ⟨i.val, by omega⟩).val :=
              congrArg (Fin.val : Fin (m + 1) → ℕ) hk
            simpa using Fin.ext hval
          · have h1 : (v₁ i).val = 0 := by
              by_contra h0
              have hb := htoW_lt v₁ hv₁ i hiq h0
              simp only [IOf, Finset.mem_filter, Finset.mem_Icc] at hb
              omega
            have h2 : (v₂ i).val = 0 := by
              by_contra h0
              have hb := htoW_lt v₂ hv₂ i hiq h0
              simp only [IOf, Finset.mem_filter, Finset.mem_Icc] at hb
              omega
            exact Fin.ext (h1.trans h2.symm)
      · intro w hw
        simp only [SOf, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rcases hw with ⟨hw_supp, hw_prod⟩
        let v : Fin (n + 1) → Fin (n + 1) := fun i =>
          if i.val = q then ⟨j, hjn⟩
          else if hlt : i.val < m + 1 then ⟨(w ⟨i.val, hlt⟩).val, by omega⟩
          else 0
        have hvq : (v qIdx).val = j := by simp [v, qIdx]
        have hv_mem : v ∈ (SOf (insert q P) n).filter (fun v => (v qIdx).val = j) := by
          simp only [Finset.mem_filter, SOf, Finset.mem_univ, true_and]
          refine ⟨⟨?_, ?_⟩, hvq⟩
          · intro i hi
            by_cases hiq : i.val = q
            · exfalso
              apply hi
              simp only [IOf, Finset.mem_filter, Finset.mem_Icc, Set.mem_insert_iff]
              exact ⟨⟨by omega, by omega⟩, Or.inl hiq⟩
            · simp only [v, hiq, ↓reduceIte]
              split_ifs with hlt
              · have hni : i.val ∉ IOf P m := by
                  intro hmem
                  apply hi
                  simp only [IOf, Finset.mem_filter, Finset.mem_Icc, Set.mem_insert_iff] at hmem ⊢
                  exact ⟨⟨hmem.1.1, by omega⟩, Or.inr hmem.2⟩
                have hw0 := hw_supp ⟨i.val, hlt⟩ hni
                exact Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) hw0)
              · rfl
          · have hmul := Finset.mul_prod_erase Finset.univ (fun x : Fin (n + 1) => x.val ^ (v x).val) (Finset.mem_univ qIdx)
            rw [← hmul, hvq]
            have hpeq : (∏ x ∈ Finset.univ.erase qIdx, x.val ^ (v x).val) =
                ∏ k : Fin (m + 1), k.val ^ (w k).val := by
              apply prod_erase_eq_of_eq hmn v w qIdx
              · intro i hne hgt
                have hiq : i.val ≠ q := fun h => hne (Fin.ext h)
                have hnl : ¬ (i.val ≤ m) := by omega
                simp [v, hiq, hnl]
              · intro k hkq
                have hkq' : k.val ≠ q := hkq
                have hle : k.val ≤ m := by omega
                simp [v, hkq', hle]
              · intro k hkq
                have hkq' : k.val = q := hkq
                have hni : k.val ∉ IOf P m := by
                  simp only [IOf, Finset.mem_filter, Finset.mem_Icc]
                  intro hmem; exact hqP (hkq' ▸ hmem.2)
                exact congrArg Fin.val (hw_supp k hni)
            rw [hpeq, hw_prod]
            simpa [qIdx, mul_comm] using hmq
        refine ⟨v, hv_mem, ?_⟩
        funext k
        by_cases hkq : k.val = q
        · simp only [hkq, ↓reduceIte]
          have hni : k.val ∉ IOf P m := by
            simp only [IOf, Finset.mem_filter, Finset.mem_Icc]
            intro hmem; exact hqP (hkq ▸ hmem.2)
          exact (hw_supp k hni).symm
        · simp only [hkq, ↓reduceIte]
          have hle : k.val ≤ m := by omega
          have hvk : (v ⟨k.val, by omega⟩).val = (w k).val := by
            simp [v, hkq, hle]
          have hwk_lt : (v ⟨k.val, by omega⟩).val < m + 1 := by
            rw [hvk]; exact (w k).isLt
          simp only [hwk_lt, ↓reduceDIte]
          exact Fin.ext hvk
    · rw [if_neg hd]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv hvq
      simp only [SOf, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hdvd := dvd_le_of_prod hn hv.2 qIdx
      rw [hvq] at hdvd
      exact hd hdvd
  · have hIeq : IOf (insert q P) n = IOf P n := by
      ext x
      simp only [IOf, Finset.mem_filter, Finset.mem_Icc, Set.mem_insert_iff]
      constructor
      · rintro ⟨hx, rfl | hxP⟩
        · omega
        · exact ⟨hx, hxP⟩
      · rintro ⟨hx, hxP⟩
        exact ⟨hx, Or.inr hxP⟩
    have hSeq : SOf (insert q P) n = SOf P n := by
      simp only [SOf, hIeq]
    rw [hSeq]
    symm
    rw [Finset.sum_eq_single 0]
    · have hdiv : n / q ^ 0 = n := by simp
      rw [if_pos (by simp), hdiv]
    · intro j _ hj0
      have hnd : ¬ (q ^ j ∣ n) := by
        intro hd
        have hle : q ^ j ≤ n := Nat.le_of_dvd (by omega) hd
        have hqj : q ≤ q ^ j := Nat.le_self_pow hj0 q
        omega
      rw [if_neg hnd]
    · intro h0
      exact False.elim (h0 (Finset.mem_range.mpr (by omega)))

private lemma sum_insert_eq (P : Set ℕ) (q : ℕ) (hP : ∀ p ∈ P, 2 ≤ p)
    (hq : 2 ≤ q) (hqP : q ∉ P) (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (SOf (insert q P) n).card) =
      ∑ j ∈ Finset.range (N + 1), ∑ m ∈ Finset.Icc 1 (N / q ^ j), (SOf P m).card := by
  have h1 : (∑ n ∈ Finset.Icc 1 N, (SOf (insert q P) n).card) =
      ∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range (N + 1),
        if q ^ j ∣ n then (SOf P (n / q ^ j)).card else 0 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    rw [card_insert_eq P q hP hq hqP n hn1]
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hnj
    have hgt : n < j := by
      simp only [Finset.mem_range] at hnj; omega
    have hnd : ¬ (q ^ j ∣ n) := by
      intro hd
      have hle : q ^ j ≤ n := Nat.le_of_dvd (by omega) hd
      have hlt := lt_pow_of_ge_two hq j
      omega
    rw [if_neg hnd]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun n _ => n / q ^ j) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    rcases hn with ⟨⟨hn1, hnN⟩, hd⟩
    refine ⟨?_, Nat.div_le_div_right hnN⟩
    have hmq : (n / q ^ j) * q ^ j = n := Nat.div_mul_cancel hd
    rcases Nat.eq_zero_or_pos (n / q ^ j) with h0 | hp
    · rw [h0, zero_mul] at hmq; omega
    · exact hp
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_filter] at hn₁ hn₂
    calc n₁ = (n₁ / q ^ j) * q ^ j := (Nat.div_mul_cancel hn₁.2).symm
      _ = (n₂ / q ^ j) * q ^ j := by rw [heq]
      _ = n₂ := Nat.div_mul_cancel hn₂.2
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    have hqp : 0 < q ^ j := pow_pos (by omega) j
    refine ⟨m * q ^ j, ?_, Nat.mul_div_cancel m hqp⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, dvd_mul_left (q ^ j) m⟩
    · exact Nat.mul_pos (by omega) hqp
    · exact (Nat.le_div_iff_mul_le hqp).mp hm.2
  · intro _ _; rfl

end Am81Cut2Aux

theorem Conjectures.TriangleLogSaving.Am81Cut2 : (open scoped Classical in
∀ (P : Set ℕ) (q : ℕ), (∀ p ∈ P, 2 ≤ p) → 2 ≤ q → q ∉ P →
  let P' : Set ℕ := insert q P
  let dOf := fun (Q : Set ℕ) (n : ℕ) =>
    let I := (Finset.Icc 2 n).filter (fun p => p ∈ Q)
    ((Finset.univ : Finset (Fin (n + 1) → Fin (n + 1))).filter
      (fun v => (∀ i, i.val ∉ I → v i = 0) ∧ (∏ i, i.val ^ (v i).val) = n)).card
  (∀ n : ℕ, 1 ≤ n →
    dOf P' n = ∑ j ∈ Finset.range (n + 1), if q ^ j ∣ n then dOf P (n / q ^ j) else 0) ∧
  (∀ N : ℕ, 1 ≤ N →
    (∑ n ∈ Finset.Icc 1 N, dOf P' n) =
      ∑ j ∈ Finset.range (N + 1), ∑ m ∈ Finset.Icc 1 (N / q ^ j), dOf P m)) := by
  intro P q hP hq hqP
  refine ⟨fun n hn => Am81Cut2Aux.card_insert_eq P q hP hq hqP n hn,
    fun N hN => Am81Cut2Aux.sum_insert_eq P q hP hq hqP N hN⟩
