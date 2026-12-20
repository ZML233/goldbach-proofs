import Mathlib

private def repairPairs (A : Finset ℕ) (P : Finset (Finset ℕ)) : Prop :=
  (∀ e ∈ P, e.card = 2 ∧ e ⊆ A) ∧ (P : Set (Finset ℕ)).PairwiseDisjoint id

private theorem repairExtend {A B e : Finset ℕ} {P : Finset (Finset ℕ)}
    (hP : repairPairs A P) (hAB : A ⊆ B) (heB : e ⊆ B) (hec : e.card = 2)
    (hd : Disjoint e A) :
    repairPairs B (insert e P) ∧ (insert e P).card = P.card + 1 := by
  have hl (D : Finset ℕ) (hD : D ∈ P) : Disjoint e D := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.disjoint_left.mp hd) hx ((hP.1 D hD).2 hy)
  have hen : e ∉ P := by
    intro he
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    exact (Finset.disjoint_left.mp (hl e he)) hx hx
  refine ⟨⟨?_, ?_⟩, Finset.card_insert_of_notMem hen⟩
  · intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hD
    · exact ⟨hec, heB⟩
    · exact ⟨(hP.1 D hD).1, (hP.1 D hD).2.trans hAB⟩
  · intro D hD F hF hne
    by_cases heD : D = e
    · subst D
      exact hl F ((Finset.mem_insert.mp hF).resolve_left (fun h => hne h.symm))
    · have hDP : D ∈ P := (Finset.mem_insert.mp hD).resolve_left heD
      by_cases heF : F = e
      · subst F
        exact (hl D hDP).symm
      · exact hP.2 hDP ((Finset.mem_insert.mp hF).resolve_left heF) hne

private theorem repairMatch (A : Finset ℕ) :
    ∃ P, repairPairs A P ∧ 2 * P.card + A.card % 2 = A.card := by
  have aux (n : ℕ) : ∀ A : Finset ℕ, A.card = n →
      ∃ P, repairPairs A P ∧ 2 * P.card + A.card % 2 = A.card := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A hA
      by_cases hsmall : A.card < 2
      · refine ⟨∅, ?_, ?_⟩
        · constructor
          · simp
          · intro e he
            exact (Finset.notMem_empty e he).elim
        · simp [Nat.mod_eq_of_lt hsmall]
      · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        obtain ⟨j, hj⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem hi]; omega : 0 < (A.erase i).card)
        let R := (A.erase i).erase j
        have hR : R.card + 2 = A.card := by
          have h1 := Finset.card_erase_add_one hj
          have h2 := Finset.card_erase_add_one hi
          change R.card + 1 = (A.erase i).card at h1
          omega
        obtain ⟨P, hP, hc⟩ := ih R.card (by omega) R rfl
        let e : Finset ℕ := {i,j}
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hje : j ∈ A := (Finset.mem_erase.mp hj).2
        have hRc : R ⊆ A := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        have hec : e.card = 2 := by simp [e, hji.symm]
        have heA : e ⊆ A := by
          intro k hk
          rcases Finset.mem_insert.mp hk with heq | heq
          · exact heq.symm ▸ hi
          · exact (Finset.mem_singleton.mp heq).symm ▸ hje
        have hd : Disjoint e R := by
          apply Finset.disjoint_left.mpr
          intro k hk hkr
          have hkr' := Finset.mem_erase.mp hkr
          have hki := (Finset.mem_erase.mp hkr'.2).1
          rcases Finset.mem_insert.mp hk with heq | heq
          · exact hki heq
          · exact hkr'.1 (Finset.mem_singleton.mp heq)
        obtain ⟨hP', hp'⟩ := repairExtend hP hRc heA hec hd
        refine ⟨insert e P, hP', ?_⟩
        have hm : A.card % 2 = R.card % 2 := by rw [← hR]; exact Nat.add_mod_right _ _
        omega
  exact aux A.card A rfl

private theorem repairParity (n : ℕ) : (if Odd n then 1 else 0) = n % 2 := by
  by_cases h : Odd n
  · simp [h, Nat.odd_iff.mp h]
  · simp [h, Nat.not_odd_iff.mp h]


theorem Conjectures.Goldbach.Hpz27vRepairAttach : (by
  classical
  exact
    ∀ (X : Finset ℕ) (T : Finset (Finset ℕ)),
      (∀ e ∈ T, e ⊆ X ∧ e.card ≤ 2) →
      let cost := fun U : Finset (Finset ℕ) => U.card + (X \ U.biUnion id).card
      ∀ (S : Finset ℕ) (B : Finset (Finset ℕ)), S ⊆ X →
      (∀ A ∈ B, A.Nonempty) → (∀ A ∈ B, ∀ D ∈ B, A ≠ D → Disjoint A D) →
      B.biUnion id = X \ S →
      (∀ e ∈ T, Disjoint e S → e.Nonempty → ∃ A ∈ B, e ⊆ A) →
      let O := B.filter (fun A => Odd A.card)
      (∀ A ∈ B, A.powersetCard 2 ⊆ T) →
      ∀ f : ℕ → Finset ℕ, (∀ i ∈ S, f i ∈ O) →
      (∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j) →
      (∀ i ∈ S, ∃ j ∈ f i, ({i,j} : Finset ℕ) ∈ T) →
      ∃ U ⊆ T, X.card + O.card = 2 * cost U + S.card) := by
  classical
  intro X T hT cost S B hSX hne hdis hpart hloc O hpair f hf hinj hj
  let Fs (A : Finset ℕ) := S.filter (fun i => f i = A)
  let R (A : Finset ℕ) := A ∪ Fs A
  have haXS (A : Finset ℕ) (hA : A ∈ B) : A ⊆ X \ S := by
    intro i hi
    rw [← hpart]
    exact Finset.mem_biUnion.mpr ⟨A, hA, hi⟩
  have hRdis (A D : Finset ℕ) (hA : A ∈ B) (hD : D ∈ B) (hn : A ≠ D) :
      Disjoint (R A) (R D) := by
    apply Finset.disjoint_left.mpr
    intro i hi hdi
    rcases Finset.mem_union.mp hi with ha | ha
    · rcases Finset.mem_union.mp hdi with hb | hb
      · exact (Finset.disjoint_left.mp (hdis A hA D hD hn)) ha hb
      · exact (Finset.mem_sdiff.mp (haXS A hA ha)).2 (Finset.mem_filter.mp hb).1
    · rcases Finset.mem_union.mp hdi with hb | hb
      · exact (Finset.mem_sdiff.mp (haXS D hD hb)).2 (Finset.mem_filter.mp ha).1
      · exact hn ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  have hlocal (A : Finset ℕ) (hA : A ∈ B) :
      ∃ P, repairPairs (R A) P ∧ P ⊆ T ∧
        2 * P.card + (if Odd A.card then 1 else 0) = A.card + 2 * (Fs A).card := by
    by_cases hh : ∃ i ∈ S, f i = A
    · obtain ⟨i, hi, hfi⟩ := hh
      obtain ⟨j, hjA, hTij⟩ := hj i hi
      rw [hfi] at hjA
      have hodd : Odd A.card := by
        have h := (Finset.mem_filter.mp (hf i hi)).2
        simpa [hfi] using h
      have hiA : i ∉ A := fun ha => (Finset.mem_sdiff.mp (haXS A hA ha)).2 hi
      have hij : i ≠ j := fun he => hiA (he.symm ▸ hjA)
      let e : Finset ℕ := {i,j}
      have hec : e.card = 2 := by simp [e, hij]
      have hFs : Fs A = {i} := by
        ext k
        simp only [Fs, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hk, hfk⟩ => hinj k hk i hi (hfk.trans hfi.symm),
          fun h => h.symm ▸ (show i ∈ S ∧ f i = A from ⟨hi, hfi⟩)⟩
      let D := A.erase j
      obtain ⟨P, hP, hpc⟩ := repairMatch D
      have hDR : D ⊆ R A := (Finset.erase_subset _ _).trans Finset.subset_union_left
      have heR : e ⊆ R A := by simp [e, R, hFs, hjA]
      have hd : Disjoint e D := by
        apply Finset.disjoint_left.mpr
        intro k hk hkD
        have hdj := Finset.mem_erase.mp hkD
        rcases Finset.mem_insert.mp hk with he | he
        · exact hiA (he ▸ hdj.2)
        · exact hdj.1 (Finset.mem_singleton.mp he)
      obtain ⟨hins, hcard⟩ := repairExtend hP hDR heR hec hd
      refine ⟨insert e P, hins, ?_, ?_⟩
      · intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hC
        · exact hTij
        · exact hpair A hA (Finset.mem_powersetCard.mpr
            ⟨(hP.1 C hC).2.trans (Finset.erase_subset _ _), (hP.1 C hC).1⟩)
      · have hD : D.card + 1 = A.card := Finset.card_erase_add_one hjA
        have ho := Nat.odd_iff.mp hodd
        have hdm : D.card % 2 = 0 := by omega
        simp only [hcard, hodd, ite_true, hFs, Finset.card_singleton]
        omega
    · have hem : Fs A = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact hh ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
      obtain ⟨P, hP, hpc⟩ := repairMatch A
      refine ⟨P, ?_, ?_, ?_⟩
      · simpa [R, hem] using hP
      · intro e he
        exact hpair A hA (Finset.mem_powersetCard.mpr ⟨(hP.1 e he).2, (hP.1 e he).1⟩)
      · simpa [hem, repairParity] using hpc
  choose M₀ hM₀ using hlocal
  let M (A : Finset ℕ) := if h : A ∈ B then M₀ A h else ∅
  have hM (A : Finset ℕ) (hA : A ∈ B) :
      repairPairs (R A) (M A) ∧ M A ⊆ T ∧
        2 * (M A).card + (if Odd A.card then 1 else 0) = A.card + 2 * (Fs A).card := by
    simpa [M, hA] using hM₀ A hA
  let U := B.biUnion M
  have hUT : U ⊆ T := by
    intro e he
    obtain ⟨A, hA, hea⟩ := Finset.mem_biUnion.mp he
    exact (hM A hA).2.1 hea
  have hMu : (B : Set (Finset ℕ)).PairwiseDisjoint M := by
    intro A hA D hD hne
    apply Finset.disjoint_left.mpr
    intro e he hd
    have he' := (hM A hA).1.1 e he
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    exact (Finset.disjoint_left.mp (hRdis A D hA hD hne))
      (he'.2 hi) (((hM D hD).1.1 e hd).2 hi)
  have hUc : U.card = ∑ A ∈ B, (M A).card := Finset.card_biUnion hMu
  have hUpair : (U : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro e he g hg hn
    obtain ⟨A, hA, hea⟩ := Finset.mem_biUnion.mp he
    obtain ⟨D, hD, hgd⟩ := Finset.mem_biUnion.mp hg
    by_cases hAD : A = D
    · subst D
      exact (hM A hA).1.2 hea hgd hn
    · apply Finset.disjoint_left.mpr
      intro i hi hj
      exact (Finset.disjoint_left.mp (hRdis A D hA hD hAD))
        (((hM A hA).1.1 e hea).2 hi) (((hM D hD).1.1 g hgd).2 hj)
  have hcover : U.biUnion id ⊆ X := by
    intro i hi
    obtain ⟨e, he, hie⟩ := Finset.mem_biUnion.mp hi
    exact (hT e (hUT he)).1 hie
  have hcc : (U.biUnion id).card = 2 * U.card := by
    rw [Finset.card_biUnion hUpair]
    calc
      _ = ∑ _e ∈ U, 2 := by
        apply Finset.sum_congr rfl
        intro e he
        obtain ⟨A, hA, hea⟩ := Finset.mem_biUnion.mp he
        exact ((hM A hA).1.1 e hea).1
      _ = _ := by simp [Nat.mul_comm]
  have hBsum : (∑ A ∈ B, A.card) = (X \ S).card := by
    rw [← hpart]
    exact (Finset.card_biUnion (fun A hA D hD hn => hdis A hA D hD hn)).symm
  have hSsum : (∑ A ∈ B, (Fs A).card) = S.card :=
    (Finset.card_eq_sum_card_fiberwise (fun i hi => (Finset.mem_filter.mp (hf i hi)).1)).symm
  have hOsum : (∑ A ∈ B, (if Odd A.card then 1 else 0 : ℕ)) = O.card := by
    rw [← Finset.sum_filter]
    simp [O]
  have heq : 2 * U.card + O.card = (X \ S).card + 2 * S.card := by
    have hsame : (∑ A ∈ B, (2 * (M A).card + (if Odd A.card then 1 else 0))) =
        ∑ A ∈ B, (A.card + 2 * (Fs A).card) :=
      Finset.sum_congr rfl fun A hA => (hM A hA).2.2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hUc, hOsum, hBsum, hSsum] at hsame
    exact hsame
  have hxcard := Finset.card_sdiff_add_card_eq_card hSX
  have hecard := Finset.card_sdiff_add_card_eq_card hcover
  refine ⟨U, hUT, ?_⟩
  change X.card + O.card = 2 * (U.card + (X \ U.biUnion id).card) + S.card
  omega

