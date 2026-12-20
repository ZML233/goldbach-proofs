import Mathlib
open Finset


theorem Conjectures.Goldbach.Hpz81mBalance : (by
  classical
  exact
    ∀ (p q : ℤ) (X Y : Finset ℤ), p ≠ q →
      let ok := fun S : Finset ℤ => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ≠ p ∧ x+y ≠ q
      Disjoint X Y → ok X → ok Y →
      (∀ T ⊆ X ∪ Y, T.Nonempty → ((X ∪ Y) \ T).Nonempty →
        ∃ x ∈ T, ∃ y ∈ (X ∪ Y) \ T, x+y = p ∨ x+y = q) →
      (X.card ≤ Y.card+1 ∧ Y.card ≤ X.card+1)) := by
  classical
  intro p q X Y _ ok hd hx hy hc
  let U := X ∪ Y
  let G := fun T : Finset ℤ => (T ×ˢ T).filter fun e => e.1 ∈ X ∧ e.2 ∈ Y ∧ (e.1+e.2=p ∨ e.1+e.2=q)
  let F := U.powerset.filter fun T => T.card ≤ (G T).card + 1
  have ef : (∅ : Finset ℤ) ∈ F := by simp [F]
  obtain ⟨T,ht,hm⟩ := exists_max_image F Finset.card ⟨∅,ef⟩
  obtain ⟨st,bt⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp st
  have eq : U = T := by
    apply Subset.antisymm _ sub
    intro y hy'
    by_contra hny
    have single : {y} ∈ F := by simp [F,hy']
    have hn := card_pos.mp (show 0 < T.card by simpa using hm _ single)
    obtain ⟨a,ha,b,hb,h⟩ := hc T sub hn ⟨y,mem_sdiff.mpr ⟨hy',hny⟩⟩
    obtain ⟨bu,bn⟩ := mem_sdiff.mp hb
    have au := sub ha
    have ab : a ≠ b := by rintro rfl; contradiction
    have e : ∃ z ∈ G (insert b T), z ∉ G T := by
      rcases mem_union.mp au with ax|ay <;> rcases mem_union.mp bu with bx|by'
      · exact False.elim (h.elim (hx _ ax _ bx ab).1 (hx _ ax _ bx ab).2)
      · exact ⟨(a,b),by simp [G,ha,ax,by',h],by simp [G,bn]⟩
      · exact ⟨(b,a),by simp [G,ha,bx,ay,add_comm b a,h],by simp [G,bn]⟩
      · exact False.elim (h.elim (hy _ ay _ by' ab).1 (hy _ ay _ by' ab).2)
    have lt : (G T).card < (G (insert b T)).card := by
      apply card_lt_card
      refine ⟨?_,fun he => e.elim fun z hz => hz.2 (he hz.1)⟩
      intro z hz
      simp only [G,mem_filter,mem_product,mem_insert] at hz ⊢
      tauto
    have hf : insert b T ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset bu sub),
      by rw [card_insert_of_notMem bn]; omega⟩
    have := hm _ hf
    rw [card_insert_of_notMem bn] at this
    omega
  rw [← eq] at bt
  have cu : U.card = X.card + Y.card := card_union_of_disjoint hd
  have bound (r : ℤ) : ((G U).filter fun e => e.1 + e.2 = r).card ≤ min X.card Y.card := by
    apply le_min
    · apply card_le_card_of_injOn Prod.fst
      · exact fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.1
      · intro a ha b hb he
        have ha' := (mem_filter.mp ha).2
        have hb' := (mem_filter.mp hb).2
        exact Prod.ext he (by omega)
    · apply card_le_card_of_injOn Prod.snd
      · exact fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.2.1
      · intro a ha b hb he
        have ha' := (mem_filter.mp ha).2
        have hb' := (mem_filter.mp hb).2
        exact Prod.ext (by omega) he
  have s : G U ⊆ ((G U).filter fun e => e.1 + e.2 = p) ∪ ((G U).filter fun e => e.1 + e.2 = q) := by
    intro e he
    simp only [mem_union,mem_filter,he,true_and]
    exact (mem_filter.mp he).2.2.2
  have := ((card_le_card s).trans (card_union_le _ _)).trans (Nat.add_le_add (bound p) (bound q))
  omega


