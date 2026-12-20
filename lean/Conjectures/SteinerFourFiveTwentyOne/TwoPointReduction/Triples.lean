import Conjectures.SteinerFourFiveTwentyOne.TwoPointReduction.Base
noncomputable section
open Finset
namespace Reduction21

private def covered (P : Family) (T : Block) : Block :=
  (P.filter fun B => T ⊆ B).biUnion fun B => B \ T

private def missing (a b : Pt) (P : Family) (T : Block) : Block :=
  (univ \ insert a (insert b T)) \ covered P T

private theorem card_covered {a b : Pt} {P : Family} {T : Block}
    (hp : Packing a b P) (ht : Good a b 3 T) :
    (covered P T).card = 2 * degree P T := by
  have hd : (↑(P.filter fun B => T ⊆ B) : Set Block).PairwiseDisjoint
      (fun B => B \ T) := by
    intro B hB C hC hne
    obtain ⟨hb, htb⟩ := mem_filter.mp hB
    obtain ⟨hc, htc⟩ := mem_filter.mp hC
    have he : T = B ∩ C :=
      eq_of_subset_of_card_le (subset_inter htb htc) (ht.1 ▸ hp.2 B hb C hc hne)
    apply disjoint_left.mpr
    intro x hx hy
    apply (mem_sdiff.mp hx).2
    rw [he]
    exact mem_inter.mpr ⟨(mem_sdiff.mp hx).1, (mem_sdiff.mp hy).1⟩
  unfold covered
  rw [card_biUnion hd]
  calc
    _ = ∑ _B ∈ P.filter (fun B => T ⊆ B), 2 := by
      apply sum_congr rfl
      intro B hB
      obtain ⟨hb, htb⟩ := mem_filter.mp hB
      rw [card_sdiff_of_subset htb, (hp.1 B hb).1, ht.1]
    _ = 2 * degree P T := by simp [degree, Nat.mul_comm]

private theorem count_missing {a b : Pt} {P : Family} {T : Block}
    (hab : a ≠ b) (hp : Packing a b P) (ht : Good a b 3 T) :
    (missing a b P T).card + 2 * degree P T = 16 := by
  have hs : covered P T ⊆ univ \ insert a (insert b T) := by
    intro x hx
    obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
    obtain ⟨_, ha, hb⟩ := hp.1 B (mem_filter.mp hB).1
    obtain ⟨hxb, hxt⟩ := mem_sdiff.mp hxB
    refine mem_sdiff.mpr ⟨mem_univ x, ?_⟩
    simp only [mem_insert]
    rintro (rfl | rfl | h)
    · exact ha hxb
    · exact hb hxb
    · exact hxt h
  have ha : a ∉ insert b T := by simp [hab, ht.2.1]
  unfold missing
  rw [← card_covered hp ht, card_sdiff_add_card_eq_card hs,
    card_sdiff_of_subset (subset_univ _), card_insert_of_notMem ha,
    card_insert_of_notMem ht.2.2, ht.1, card_univ, Fintype.card_fin]

private theorem mem_missing {a b x : Pt} {P : Family} {T : Block}
    (ht : Good a b 3 T) :
    x ∈ missing a b P T ↔ x ∉ T ∧ Hole a b P (insert x T) := by
  constructor
  · intro hx
    obtain ⟨hu, hn⟩ := mem_sdiff.mp hx
    have h := (mem_sdiff.mp hu).2
    simp only [mem_insert, not_or] at h
    obtain ⟨hxa, hxb, hxt⟩ := h
    refine ⟨hxt, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [card_insert_of_notMem hxt, ht.1]
    · simp [Ne.symm hxa, ht.2.1]
    · simp [Ne.symm hxb, ht.2.2]
    · intro B hb hs
      obtain ⟨hxB, htB⟩ := insert_subset_iff.mp hs
      exact hn (mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨hb, htB⟩, mem_sdiff.mpr ⟨hxB, hxt⟩⟩)
  · rintro ⟨hxt, ⟨_, ha, hb⟩, hn⟩
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simp only [mem_insert, not_or] at ha hb ⊢
      exact ⟨Ne.symm ha.1, Ne.symm hb.1, hxt⟩
    · intro hx
      obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
      obtain ⟨hbP, htB⟩ := mem_filter.mp hB
      exact hn B hbP (insert_subset (mem_sdiff.mp hxB).1 htB)

private theorem hole_point {a b : Pt} {P : Family} {T Q : Block}
    (ht : Good a b 3 T) (hq : Hole a b P Q) (hs : T ⊆ Q) :
    ∃ x ∈ missing a b P T, insert x T = Q := by
  have hcard : (Q \ T).card = 1 := by
    rw [card_sdiff_of_subset hs, hq.1.1, ht.1]
  obtain ⟨x, hx⟩ := card_eq_one.mp hcard
  have hxt : x ∉ T := (mem_sdiff.mp (hx.symm ▸ mem_singleton_self x : x ∈ Q \ T)).2
  have he := sdiff_union_of_subset hs
  rw [hx, singleton_union] at he
  refine ⟨x, (mem_missing ht).mpr ⟨hxt, ?_⟩, he⟩
  rw [he]
  exact hq

private theorem color_injective {a b : Pt} {P : Family} {T : Block} {c : Block → Bool}
    (hc : Color a b P c) (ht : Good a b 3 T) :
    Set.InjOn (fun x => c (insert x T)) (↑(missing a b P T) : Set Pt) := by
  intro x hx y hy he
  obtain ⟨_, hq⟩ := (mem_missing ht).mp hx
  obtain ⟨_, hr⟩ := (mem_missing ht).mp hy
  by_contra hne
  have hi : insert x T ∩ insert y T = T := by
    ext z
    simp only [mem_inter, mem_insert]
    grind
  exact hc _ _ hq hr (by rw [hi, ht.1]) he

theorem triples {a b : Pt} {P : Family} {c : Block → Bool} (hab : a ≠ b)
    (hp : Packing a b P) (hc : Color a b P c) : TripleLaw a b P c := by
  intro T ht
  let colors := (missing a b P T).image fun x => c (insert x T)
  have hinj := color_injective hc ht
  have hsize : colors.card = (missing a b P T).card := card_image_iff.mpr hinj
  have hbound := card_le_univ colors
  rw [Fintype.card_bool] at hbound
  have hcount := count_missing hab hp ht
  by_cases hd : degree P T = 8
  · refine Or.inl ⟨hd, ?_⟩
    intro Q hq hs
    obtain ⟨x, hx, _⟩ := hole_point ht hq hs
    have hpos := card_pos.mpr ⟨x, hx⟩
    omega
  · refine Or.inr ⟨by omega, ?_⟩
    have hall : colors = univ := by
      apply eq_univ_of_card
      rw [Fintype.card_bool]
      omega
    intro i
    have hi : i ∈ colors := hall.symm ▸ mem_univ i
    obtain ⟨x, hx, hxi⟩ := mem_image.mp hi
    refine ⟨insert x T, ⟨((mem_missing ht).mp hx).2, subset_insert x T, hxi⟩, ?_⟩
    rintro Q ⟨hq, hs, hqi⟩
    obtain ⟨y, hy, rfl⟩ := hole_point ht hq hs
    have he : y = x := hinj hy hx (hqi.trans hxi.symm)
    rw [he]

end Reduction21
