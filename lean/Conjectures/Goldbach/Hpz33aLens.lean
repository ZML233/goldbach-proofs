import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

open Finset

theorem Conjectures.Goldbach.Hpz33aLens : (by
  classical
  exact
    ∀ (Q S T : Finset ℕ), S ⊆ Q → T ⊆ Q → S.card = T.card → S ≠ T →
      ((Q.powersetCard S.card).filter (fun X => (S \ X).card = 1 ∧ (T \ X).card = 1)).card =
        if (S \ T).card = 1 then Q.card - 2 else if (S \ T).card = 2 then 4 else 0) := by
  classical
  intro Q S T hs ht he hne
  let U := Q \ S
  let d := (S \ T).card
  have hd : (T \ S).card = d := card_sdiff_comm he.symm
  have hpos : 0 < d := by
    by_contra! h
    have hz : S \ T = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    exact hne (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp hz) he.ge)
  let F (s a : ℕ) := insert a (S.erase s)
  let P := (S ×ˢ U).filter (fun z => d + (if z.1 ∈ T then 1 else 0) =
      1 + (if z.2 ∈ T then 1 else 0))
  have sw : ∀ s ∈ S, ∀ a ∈ U, S \ F s a = {s} ∧ F s a \ S = {a} := by
    intro s h a ha
    have hn := (mem_sdiff.mp ha).2
    constructor <;> ext x <;> simp only [F,mem_sdiff,mem_insert,mem_erase,mem_singleton] <;> grind
  have diff : ∀ s ∈ S, ∀ a ∈ U,
      (T \ F s a).card = 1 ↔ d + (if s ∈ T then 1 else 0) =
        1 + (if a ∈ T then 1 else 0) := by
    intro s h a ha
    have hn := (mem_sdiff.mp ha).2
    have hs0 : s ∉ T \ S := fun e => (mem_sdiff.mp e).2 h
    have hc : (T \ S.erase s).card = d + (if s ∈ T then 1 else 0) := by
      by_cases st : s ∈ T
      · have hu : T \ S.erase s = insert s (T \ S) := by
          ext x; simp only [mem_sdiff,mem_insert,mem_erase]; grind
        rw [hu,card_insert_of_notMem hs0,hd,if_pos st]
      · have hu : T \ S.erase s = T \ S := by
          ext x; simp only [mem_sdiff,mem_erase]; grind
        simp [hu,hd,st]
    by_cases at' : a ∈ T
    · have hax : a ∈ T \ S.erase s := mem_sdiff.mpr ⟨at',fun h => hn (mem_of_mem_erase h)⟩
      have hh : T \ F s a = (T \ S.erase s).erase a := by
        ext x; simp only [F,mem_sdiff,mem_insert,mem_erase]; grind
      rw [hh,card_erase_of_mem hax,hc,if_pos at']
      omega
    · simp [F,sdiff_insert_of_notMem at',hc,at']
  have hb : P.card =
      ((Q.powersetCard S.card).filter (fun X => (S \ X).card = 1 ∧ (T \ X).card = 1)).card := by
    refine card_bij (fun z _ => F z.1 z.2) ?_ ?_ ?_
    · rintro ⟨s,a⟩ hp
      obtain ⟨h,hc⟩ := mem_filter.mp hp
      obtain ⟨h,ha⟩ := mem_product.mp h
      have ha' := mem_sdiff.mp ha
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset ha'.1
        ((erase_subset s S).trans hs),?_⟩, ?_,(diff s h a ha).mpr hc⟩
      · change (insert a (S.erase s)).card = _
        rw [card_insert_of_notMem (fun hx => ha'.2 (mem_of_mem_erase hx)),card_erase_of_mem h]
        exact Nat.sub_add_cancel (card_pos.mpr ⟨s,h⟩)
      · rw [(sw s h a ha).1,card_singleton]
    · rintro ⟨s,a⟩ hp ⟨t,b⟩ hq eq
      obtain ⟨h,ha⟩ := mem_product.mp (mem_filter.mp hp).1
      obtain ⟨g,hb⟩ := mem_product.mp (mem_filter.mp hq).1
      change F s a = F t b at eq
      have h1 := (sw s h a ha).1
      have h2 := (sw s h a ha).2
      rw [eq,(sw t g b hb).1] at h1
      rw [eq,(sw t g b hb).2] at h2
      simp only [singleton_inj] at h1 h2
      exact Prod.ext h1.symm h2.symm
    · intro X hX
      obtain ⟨hX,h1,h2⟩ := mem_filter.mp hX
      obtain ⟨hx,hc⟩ := mem_powersetCard.mp hX
      have h3 : (X \ S).card = 1 := (card_sdiff_comm hc).trans h1
      obtain ⟨s,hss⟩ := card_eq_one.mp h1
      obtain ⟨a,haa⟩ := card_eq_one.mp h3
      have hh := mem_sdiff.mp (show s ∈ S \ X by rw [hss]; simp)
      have gg := mem_sdiff.mp (show a ∈ X \ S by rw [haa]; simp)
      have ha : a ∈ U := mem_sdiff.mpr ⟨hx gg.1,gg.2⟩
      have eq : F s a = X := by
        ext x
        have h1 := Finset.ext_iff.mp hss x
        have h2 := Finset.ext_iff.mp haa x
        simp only [F,mem_sdiff,mem_insert,mem_erase,mem_singleton] at h1 h2 ⊢
        grind
      exact ⟨⟨s,a⟩,mem_filter.mpr ⟨mem_product.mpr ⟨hh.1,ha⟩,
        (diff s hh.1 a ha).mp (by rwa [eq])⟩,eq⟩
  rw [← hb]
  have htu : T \ S ⊆ U := fun _ hz =>
    mem_sdiff.mpr ⟨ht (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
  change P.card = if d = 1 then Q.card - 2 else if d = 2 then 4 else 0
  by_cases h : d = 1
  · have ee : P = ((S ∩ T) ×ˢ (T \ S)) ∪ ((S \ T) ×ˢ (U \ (T \ S))) := by
      ext ⟨s,a⟩
      simp only [P,U,h,mem_filter,mem_product,mem_sdiff,mem_inter,mem_union]
      have hta : a ∈ T → a ∈ Q := @ht a
      by_cases hst : s ∈ T <;> by_cases hat : a ∈ T <;> simp [hst,hat] <;> grind
    have dis : Disjoint ((S ∩ T) ×ˢ (T \ S)) ((S \ T) ×ˢ (U \ (T \ S))) := by
      refine disjoint_left.mpr fun z h1 h2 => ?_
      exact (mem_sdiff.mp (mem_product.mp h2).1).2 (mem_inter.mp (mem_product.mp h1).1).2
    have hq : U.card + S.card = Q.card := card_sdiff_add_card_eq_card hs
    have ht' := card_sdiff_add_card_eq_card htu
    have hs' := card_sdiff_add_card_inter S T
    rw [if_pos h,ee,card_union_of_disjoint dis,card_product,card_product,hd,show (S \ T).card = 1 from h,h,mul_one,one_mul]
    dsimp only [d] at h hd
    omega
  · rw [if_neg h]
    by_cases g : d = 2
    · have ee : P = (S \ T) ×ˢ (T \ S) := by
        ext ⟨s,a⟩
        simp only [P,U,g,mem_filter,mem_product,mem_sdiff]
        have hta : a ∈ T → a ∈ Q := @ht a
        by_cases hst : s ∈ T <;> by_cases hat : a ∈ T <;> simp [hst,hat] <;> grind
      rw [if_pos g,ee,card_product,hd,show (S \ T).card = 2 from g,g]
    · have ee : P = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z hz
        have hp := (mem_filter.mp hz).2
        split_ifs at hp <;> omega
      rw [if_neg g,ee,card_empty]
