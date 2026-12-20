import Mathlib
open Finset

private abbrev Block43 := Finset (Finset ℕ)

set_option maxHeartbeats 2400000 in
theorem Conjectures.Goldbach.Hpy25vWidthPack : (by
  classical
  exact
    ∀ (E T : Finset (Finset ℕ)),
      (∀ e ∈ E, e.card = 2) →
      (∀ t ∈ T, t.card = 3 ∧ t.powersetCard 2 ⊆ E) →
      let edges := fun U : Finset (Finset ℕ) => U.biUnion (fun t => t.powersetCard 2)
      ∀ b : ℕ,
      ((∃ U ⊆ T, U.card + (E \ edges U).card ≤ b) ↔
        (∃ P : Finset (Finset (Finset ℕ)),
          (∀ A ∈ P, 2 ≤ A.card ∧ ∃ t ∈ T, A ⊆ t.powersetCard 2) ∧
          (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
          E.card ≤ b + ∑ A ∈ P, (A.card - 1)))) := by
  classical
  intro E T _ hT edges b
  have inside (U : Block43) (hu : U ⊆ T) : edges U ⊆ E := by
    intro e he
    obtain ⟨t,ht,het⟩ := mem_biUnion.mp he
    exact (hT t (hu ht)).2 het
  constructor
  · rintro ⟨U,hU,hu⟩
    have build (W : Block43) :
        ∃ P : Finset Block43,
          (∀ A ∈ P, 2 ≤ A.card ∧ ∃ t ∈ W, A ⊆ t.powersetCard 2) ∧
          (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
          (edges W).card ≤ W.card + ∑ A ∈ P, (A.card - 1) := by
      induction W using Finset.induction_on with
      | empty => exact ⟨∅,by simp,by simp,by simp [edges]⟩
      | @insert t W ht ih =>
        obtain ⟨P,hP,hd,hn⟩ := ih
        let N := t.powersetCard 2 \ edges W
        have c : N.card + (edges W).card = (edges (insert t W)).card := by
          unfold N
          rw [card_sdiff_add_card]
          simp [edges]
        have ct := card_insert_of_notMem ht
        have old (A) (ha : A ∈ P) : 2 ≤ A.card ∧ ∃ y ∈ insert t W, A ⊆ y.powersetCard 2 := by
          obtain ⟨h,y,hy,hs⟩ := hP A ha
          exact ⟨h,y,mem_insert_of_mem hy,hs⟩
        by_cases hN : 2 ≤ N.card
        · have dn (A) (ha : A ∈ P) : Disjoint N A := by
            obtain ⟨_,y,hy,hs⟩ := hP A ha
            exact disjoint_left.mpr fun e he heA =>
              (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨y,hy,hs heA⟩)
          have new : N ∉ P := by
            intro hin
            obtain ⟨e,he⟩ := card_pos.mp (show 0 < N.card by omega)
            exact disjoint_left.mp (dn N hin) he he
          refine ⟨insert N P,?_,?_,?_⟩
          · intro A ha
            rcases mem_insert.mp ha with rfl | h
            · exact ⟨hN,t,mem_insert_self _ _,fun _ h => (mem_sdiff.mp h).1⟩
            · exact old _ h
          · intro A ha B hb ne
            rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
            · exact (ne rfl).elim
            · exact dn _ hb
            · exact (dn _ ha).symm
            · exact hd _ ha _ hb ne
          · rw [sum_insert new]
            generalize (∑ A ∈ P, (A.card - 1)) = w at hn ⊢
            omega
        · exact ⟨P,old,hd,by omega⟩
    obtain ⟨P,hP,hd,hn⟩ := build U
    refine ⟨P,?_,hd,?_⟩
    · intro A ha
      obtain ⟨h,t,ht,hs⟩ := hP A ha
      exact ⟨h,t,hU ht,hs⟩
    · have := card_sdiff_add_card_eq_card (inside U hU)
      generalize (∑ A ∈ P, (A.card - 1)) = w at hn ⊢
      omega
  · rintro ⟨P,hP,hd,hn⟩
    have pick (A : Block43) : ∃ t : Finset ℕ, A ∈ P → t ∈ T ∧ A ⊆ t.powersetCard 2 := by
      by_cases h : A ∈ P
      · obtain ⟨t,ht,ha⟩ := (hP A h).2
        exact ⟨t,fun _ => ⟨ht,ha⟩⟩
      · exact ⟨∅,fun ha => (h ha).elim⟩
    choose f hf using pick
    let U := P.image f
    have hU : U ⊆ T := by
      intro t ht
      obtain ⟨A,hA,rfl⟩ := mem_image.mp ht
      exact (hf A hA).1
    have covers : P.biUnion id ⊆ edges U := by
      intro e he
      obtain ⟨A,hA,ha⟩ := mem_biUnion.mp he
      exact mem_biUnion.mpr ⟨f A,mem_image_of_mem f hA,(hf A hA).2 ha⟩
    have sz := card_le_card covers
    have disj : (P : Set Block43).PairwiseDisjoint id := fun {A} ha {B} hb ne => hd A ha B hb ne
    rw [card_biUnion disj] at sz
    have eq : (∑ A ∈ P, (A.card - 1)) + P.card = ∑ A ∈ P, (id A).card := by
      calc
        _ = (∑ A ∈ P, (A.card - 1)) + ∑ _A ∈ P, 1 := by simp
        _ = _ := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun A ha => ?_
          have := (hP A ha).1
          simp only [id]
          omega
    rw [← eq] at sz
    generalize (∑ A ∈ P, (A.card - 1)) = w at sz hn
    have im : U.card ≤ P.card := card_image_le
    have := card_sdiff_add_card_eq_card (inside U hU)
    exact ⟨U,hU,by omega⟩
