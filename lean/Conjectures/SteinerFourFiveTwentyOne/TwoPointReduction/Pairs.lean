import Conjectures.SteinerFourFiveTwentyOne.TwoPointReduction.Base
noncomputable section
open Finset
namespace Reduction21

private def ground (a b : Pt) : Block := (univ.erase a).erase b

private theorem ground_card {a b : Pt} (hab : a ≠ b) : (ground a b).card = 19 := by
  have hb : b ∈ (univ : Block).erase a := mem_erase.mpr ⟨hab.symm, mem_univ _⟩
  rw [ground, card_erase_of_mem hb, card_erase_of_mem (mem_univ a)]
  simp [Pt]

private theorem good_iff_ground {a b : Pt} {n : ℕ} {T : Block} :
    Good a b n T ↔ T ⊆ ground a b ∧ T.card = n := by
  constructor
  · rintro ⟨hc, ha, hb⟩
    refine ⟨?_, hc⟩
    intro x hx
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hx hb,
      mem_erase.mpr ⟨ne_of_mem_of_not_mem hx ha, mem_univ _⟩⟩
  · rintro ⟨hs, hc⟩
    exact ⟨hc, fun ha => (mem_erase.mp (mem_erase.mp (hs ha)).2).1 rfl,
      fun hb => (mem_erase.mp (hs hb)).1 rfl⟩

private theorem sum_degrees {α : Type} (S : Finset α) (f : α → Block) (P : Family) :
    ∑ x ∈ S, degree P (f x) = ∑ B ∈ P, (S.filter fun x => f x ⊆ B).card := by
  simp only [degree, card_filter]
  exact sum_comm

private theorem extension_sum {a b : Pt} {P : Family} {R : Block}
    (hp : Packing a b P) (hr : Good a b 2 R) :
    ∑ x ∈ ground a b \ R, degree P (insert x R) = 3 * degree P R := by
  rw [sum_degrees (ground a b \ R) (fun x => insert x R) P, degree, card_filter, mul_sum]
  refine sum_congr rfl ?_
  intro B hB
  by_cases h : R ⊆ B
  · have hsub := (good_iff_ground.mp (hp.1 B hB)).1
    have he : ((ground a b \ R).filter fun x => insert x R ⊆ B) = B \ R := by
      ext x
      simp only [mem_filter, mem_sdiff, insert_subset_iff]
      exact ⟨fun hx => ⟨hx.2.1, hx.1.2⟩, fun hx => ⟨⟨hsub hx.1, hx.2⟩, hx.1, h⟩⟩
    rw [he, card_sdiff_of_subset h, (hp.1 B hB).1, hr.1, ite_eq_left h]
    decide
  · simp [insert_subset_iff, h]

private theorem pair_sum {a b : Pt} {P : Family}
    (hp : Packing a b P) (hn : P.card = 684) :
    ∑ R ∈ (ground a b).powersetCard 2, degree P R = 684 * 10 := by
  rw [sum_degrees ((ground a b).powersetCard 2) (fun R => R) P, ← hn]
  refine sum_const_nat ?_
  intro B hB
  have hsub := (good_iff_ground.mp (hp.1 B hB)).1
  have he : ((ground a b).powersetCard 2).filter (fun R => R ⊆ B) = B.powersetCard 2 := by
    ext R
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hsub, h.2⟩, h.1⟩⟩
  rw [he, card_powersetCard, (hp.1 B hB).1]
  decide

private theorem good_extension {a b x : Pt} {R : Block}
    (hr : Good a b 2 R) (hx : x ∈ ground a b \ R) : Good a b 3 (insert x R) := by
  obtain ⟨hxV, hxR⟩ := mem_sdiff.mp hx
  apply good_iff_ground.mpr
  refine ⟨insert_subset_iff.mpr ⟨hxV, (good_iff_ground.mp hr).1⟩, ?_⟩
  rw [card_insert_of_notMem hxR, hr.1]

private theorem count_eights {a b : Pt} {P : Family} {c : Block → Bool} {R : Block}
    (hab : a ≠ b) (hp : Packing a b P) (ht : TripleLaw a b P c) (hr : Good a b 2 R) :
    3 * degree P R = 119 + ((ground a b \ R).filter fun x => degree P (insert x R) = 8).card := by
  have hcard : (ground a b \ R).card = 17 := by
    rw [card_sdiff_of_subset (good_iff_ground.mp hr).1, ground_card hab, hr.1]
  calc
    3 * degree P R = ∑ x ∈ ground a b \ R, degree P (insert x R) :=
      (extension_sum hp hr).symm
    _ = ∑ x ∈ ground a b \ R, (7 + if degree P (insert x R) = 8 then 1 else 0) := by
      refine sum_congr rfl ?_
      intro x hx
      rcases ht _ (good_extension hr hx) with h | h <;> simp [h.1]
    _ = _ := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, hcard, card_filter]

theorem pairs {a b : Pt} {P : Family} {c : Block → Bool} (hab : a ≠ b) (hp : Packing a b P)
    (hn : P.card = 684) (ht : TripleLaw a b P c) : PairLaw a b P := by
  have hlower : ∀ R ∈ (ground a b).powersetCard 2, 40 ≤ degree P R := by
    intro R hR
    have hr := good_iff_ground.mpr (mem_powersetCard.mp hR)
    have h := count_eights hab hp ht hr
    omega
  have heq : ∀ R ∈ (ground a b).powersetCard 2, 40 = degree P R := by
    apply (sum_eq_sum_iff_of_le hlower).mp
    rw [pair_sum hp hn, sum_const, smul_eq_mul, card_powersetCard, ground_card hab]
    decide
  intro R hr
  have hdeg := heq R (mem_powersetCard.mpr (good_iff_ground.mp hr))
  have hone : ((ground a b \ R).filter fun x => degree P (insert x R) = 8).card = 1 := by
    have h := count_eights hab hp ht hr
    omega
  obtain ⟨x, hx⟩ := card_eq_one.mp hone
  have hmem := mem_filter.mp (hx.symm ▸ mem_singleton_self x :
    x ∈ (ground a b \ R).filter fun y => degree P (insert y R) = 8)
  refine ⟨insert x R, ⟨good_extension hr hmem.1, subset_insert x R, hmem.2⟩, ?_⟩
  rintro T ⟨hT, hRT, h8⟩
  have hdiff : (T \ R).card = 1 := by
    rw [card_sdiff_of_subset hRT, hT.1, hr.1]
  obtain ⟨y, hy⟩ := card_eq_one.mp hdiff
  have hyT : y ∈ T \ R := by rw [hy, mem_singleton]
  obtain ⟨hyT, hyR⟩ := mem_sdiff.mp hyT
  have hTy : insert y R = T := by
    rw [← singleton_union, ← hy, sdiff_union_of_subset hRT]
  have hyx : y ∈ ({x} : Block) := by
    rw [← hx, mem_filter, hTy]
    exact ⟨mem_sdiff.mpr ⟨(good_iff_ground.mp hT).1 hyT, hyR⟩, h8⟩
  rw [← hTy, mem_singleton.mp hyx]

end Reduction21
