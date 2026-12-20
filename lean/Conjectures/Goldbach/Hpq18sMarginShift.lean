import Mathlib

open scoped BigOperators
open Finset

private theorem margin_pair (T : Finset ℕ) (i j : ℕ) (hi : i ∈ T) (hj : j ∈ T)
    (hne : i ≠ j) (f g : ℕ → ℕ) (hp : g i+g j=f i+f j)
    (hrest : ∀ k ∈ T, k ≠ i → k ≠ j → g k=f k) :
    (∑ k ∈ T,g k) = ∑ k ∈ T,f k := by
  classical
  have hj' : j ∈ T.erase i := mem_erase.mpr ⟨hne.symm,hj⟩
  have hsplit (u : ℕ → ℕ) :
      (∑ k ∈ (T.erase i).erase j,u k) + u j + u i = ∑ k ∈ T,u k := by
    rw [sum_erase_add _ _ hj',sum_erase_add _ _ hi]
  have hs : (∑ k ∈ (T.erase i).erase j,g k) = ∑ k ∈ (T.erase i).erase j,f k := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨hkj,hki,hkT⟩ := (mem_erase.mp hk).1, (mem_erase.mp (mem_erase.mp hk).2).1,
      (mem_erase.mp (mem_erase.mp hk).2).2
    exact hrest k hkT hki hkj
  have h1 := hsplit g
  have h2 := hsplit f
  omega

private theorem margin_count (T : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (T.filter p).card = ∑ i ∈ T, if p i then 1 else 0 := by
  rw [card_eq_sum_ones,sum_filter]

theorem Conjectures.Goldbach.Hpq18sMarginShift : (by
  classical
  exact
    ∀ (T X : Finset ℕ) (d c : ℕ → ℕ),
      let ok := fun R : ℕ → Finset ℕ =>
        (∀ i ∈ T, R i ⊆ X ∧ (R i).card = d i) ∧
        ∀ x ∈ X, (T.filter (fun i => x ∈ R i)).card = c x
      let fail := fun (R : ℕ → Finset ℕ) (F : Finset ℕ) =>
        ∀ i ∈ F, ∀ x ∈ R i, ¬ Nat.Prime x

      ∀ (R : ℕ → Finset ℕ) (F G : Finset ℕ), ok R → F ⊆ T → G ⊆ T →
        fail R F → F.card = G.card →
        (∀ i ∈ G, ∀ j ∈ T \ G, d i ≤ d j) →
        ∃ U, ok U ∧ fail U G ∧ ∀ B : Finset ℕ,
          (T.filter (fun i => (U i).filter Nat.Prime = B)).card =
          (T.filter (fun i => (R i).filter Nat.Prime = B)).card) := by
  classical
  intro T X d c
  dsimp only
  intro R F G hR hF hG hFail hCard hBound
  let ok := fun R : ℕ → Finset ℕ =>
    (∀ i ∈ T,R i ⊆ X ∧ (R i).card=d i) ∧ ∀ x ∈ X,(T.filter (fun i => x ∈ R i)).card=c x
  let fail := fun (R : ℕ → Finset ℕ) (F : Finset ℕ) =>
    ∀ i ∈ F,∀ x ∈ R i,¬Nat.Prime x
  let sig := fun (R : ℕ → Finset ℕ) B => (T.filter (fun i => (R i).filter Nat.Prime = B)).card
  change ∃ U, ok U ∧ fail U G ∧ ∀ B, sig U B = sig R B
  have hAux (n : ℕ) : ∀ (R : ℕ → Finset ℕ) (F : Finset ℕ), ok R → F ⊆ T → fail R F →
      F.card=G.card → (G \ F).card=n → ∃ U, ok U ∧ fail U G ∧ ∀ B, sig U B=sig R B := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro R F hR hF hf hcard hn
      by_cases hGF : G ⊆ F
      · have hEq : G=F := eq_of_subset_of_card_le hGF (by omega)
        exact ⟨R,hR,hEq.symm ▸ hf,fun _ => rfl⟩
      · obtain ⟨i,hiG,hiF⟩ : ∃ i, i ∈ G ∧ i ∉ F := by
          by_contra h
          apply hGF
          intro i hi
          by_contra h'
          exact h ⟨i,hi,h'⟩
        have hFG : ¬F ⊆ G := fun h => hGF (eq_of_subset_of_card_le h (by omega)).symm.subset
        obtain ⟨j,hjF,hjG⟩ : ∃ j, j ∈ F ∧ j ∉ G := by
          by_contra h
          apply hFG
          intro j hj
          by_contra h'
          exact h ⟨j,hj,h'⟩
        have hiT := hG hiG
        have hjT := hF hjF
        have hij : i ≠ j := fun h => hiF (h ▸ hjF)
        have hle : d i ≤ d j := hBound i hiG j (mem_sdiff.mpr ⟨hjT,hjG⟩)
        obtain ⟨hiX,hiD⟩ := hR.1 i hiT
        obtain ⟨hjX,hjD⟩ := hR.1 j hjT
        have hDiff := card_le_card_sdiff_add_card (s := R j) (t := R i)
        have hK : d j-d i ≤ (R j \ R i).card := by omega
        obtain ⟨W,hW,hWcard⟩ := Finset.exists_subset_card_eq hK
        have hWj : W ⊆ R j := hW.trans sdiff_subset
        have hWi : Disjoint (R i) W := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hW hy)).2 hx
        let Q := fun k => if k=i then R j \ W else if k=j then R i ∪ W else R k
        have hQi : Q i = R j \ W := by simp [Q]
        have hQj : Q j = R i ∪ W := by simp [Q,hij.symm]
        have hQother (k : ℕ) (hi : k ≠ i) (hj : k ≠ j) : Q k=R k := by simp [Q,hi,hj]
        have hQrows : ∀ k ∈ T,Q k ⊆ X ∧ (Q k).card=d k := by
          intro k hk
          by_cases hki : k=i
          · subst k
            rw [hQi]
            refine ⟨sdiff_subset.trans hjX,?_⟩
            rw [card_sdiff_of_subset hWj,hjD,hWcard]
            omega
          · by_cases hkj : k=j
            · subst k
              rw [hQj]
              refine ⟨union_subset hiX (hWj.trans hjX),?_⟩
              rw [card_union_of_disjoint hWi,hiD,hWcard]
              omega
            · rw [hQother k hki hkj]
              exact hR.1 k hk
        have hQcols (x : ℕ) (hx : x ∈ X) : (T.filter (fun k => x ∈ Q k)).card=c x := by
          rw [← hR.2 x hx, margin_count, margin_count]
          apply margin_pair T i j hiT hjT hij
          · rw [hQi,hQj]
            by_cases hxW : x ∈ W
            · have hxj := hWj hxW
              have hxi := (mem_sdiff.mp (hW hxW)).2
              simp [hxW,hxj,hxi]
            · simp [hxW,add_comm]
          · intro k hk hki hkj
            rw [hQother k hki hkj]
        have hQok : ok Q := ⟨hQrows,hQcols⟩
        have hRf : (R j).filter Nat.Prime=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          exact hf j hjF x (mem_filter.mp hx).1 (mem_filter.mp hx).2
        have hQif : (Q i).filter Nat.Prime=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          rw [hQi] at hx
          exact hf j hjF x (mem_sdiff.mp (mem_filter.mp hx).1).1 (mem_filter.mp hx).2
        have hQjf : (Q j).filter Nat.Prime=(R i).filter Nat.Prime := by
          rw [hQj]
          ext x
          simp only [mem_filter,mem_union]
          constructor
          · rintro ⟨h | h,hp⟩
            · exact ⟨h,hp⟩
            · exact (hf j hjF x (hWj h) hp).elim
          · exact fun ⟨h,hp⟩ => ⟨Or.inl h,hp⟩
        have hSig (B : Finset ℕ) : sig Q B=sig R B := by
          dsimp only [sig]
          rw [margin_count,margin_count]
          apply margin_pair T i j hiT hjT hij
          · simp [hQif,hQjf,hRf,add_comm]
          · intro k hk hki hkj
            rw [hQother k hki hkj]
        let F' := insert i (F.erase j)
        have hFT' : F' ⊆ T := by
          intro k hk
          rcases mem_insert.mp hk with rfl | h
          · exact hiT
          · exact hF (mem_erase.mp h).2
        have hFc' : F'.card=G.card := by
          rw [card_insert_of_notMem (show i ∉ F.erase j from fun h => hiF (mem_erase.mp h).2),
            card_erase_of_mem hjF]
          have hpos : 0 < F.card := card_pos.mpr ⟨j,hjF⟩
          omega
        have hFfail' : fail Q F' := by
          intro k hk x hx
          rcases mem_insert.mp hk with rfl | h
          · rw [hQi] at hx
            exact hf j hjF x (mem_sdiff.mp hx).1
          · obtain ⟨hkj,hkF⟩ := mem_erase.mp h
            have hki : k ≠ i := fun h => hiF (h ▸ hkF)
            rw [hQother k hki hkj] at hx
            exact hf k hkF x hx
        have hEq : G \ F' = (G \ F).erase i := by
          ext k
          by_cases hki : k=i
          · subst k
            simp [F']
          · by_cases hkj : k=j
            · subst k
              simp [F',hjG,hki]
            · simp only [F',mem_sdiff,mem_insert,mem_erase,hki,hkj,false_or,true_and]
              tauto
        have hlt : (G \ F').card < n := by
          rw [hEq,← hn]
          exact card_erase_lt_of_mem (mem_sdiff.mpr ⟨hiG,hiF⟩)
        obtain ⟨U,hU,hfU,hSigU⟩ := ih _ hlt Q F' hQok hFT' hFfail' hFc' rfl
        exact ⟨U,hU,hfU,fun B => (hSigU B).trans (hSig B)⟩
  exact hAux _ R F hR hF hFail hCard rfl
