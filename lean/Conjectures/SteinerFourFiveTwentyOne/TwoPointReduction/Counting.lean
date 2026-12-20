import Conjectures.SteinerFourFiveTwentyOne.TwoPointReduction.Base

noncomputable section

open Finset

namespace Reduction21

private theorem countExtensions {D : Family} (hd : Design D) (T : Block) (hT : T.card ≤ 4) :
    degree D T * Nat.choose (5 - T.card) (4 - T.card) =
      Nat.choose (21 - T.card) (4 - T.card) := by
  let blocks := D.filter (T ⊆ ·)
  let extensions := fun B : Block => (B.powersetCard 4).filter (T ⊆ ·)
  have cover : blocks.biUnion extensions = extensions univ := by
    ext Q
    constructor
    · intro h
      obtain ⟨B, _, hQ⟩ := mem_biUnion.mp h
      obtain ⟨hQB, hTQ⟩ := mem_filter.mp hQ
      exact mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨subset_univ Q, (mem_powersetCard.mp hQB).2⟩, hTQ⟩
    · intro h
      obtain ⟨hQ, hTQ⟩ := mem_filter.mp h
      have h4 := (mem_powersetCard.mp hQ).2
      obtain ⟨B, ⟨hB, hQB⟩, _⟩ := hd.2 Q h4
      exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨hB, hTQ.trans hQB⟩,
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hQB, h4⟩, hTQ⟩⟩
  have unique : (blocks : Set Block).PairwiseDisjoint extensions := by
    intro B hB C hC hne
    apply Finset.disjoint_left.mpr
    intro Q hQB hQC
    obtain ⟨hsubB, h4⟩ := mem_powersetCard.mp (mem_filter.mp hQB).1
    have hsubC := (mem_powersetCard.mp (mem_filter.mp hQC).1).1
    exact hne ((hd.2 Q h4).unique ⟨(mem_filter.mp hB).1, hsubB⟩
      ⟨(mem_filter.mp hC).1, hsubC⟩)
  calc
    _ = ∑ _B ∈ blocks, Nat.choose (5 - T.card) (4 - T.card) := by
      rw [sum_const, smul_eq_mul]
      rfl
    _ = ∑ B ∈ blocks, (extensions B).card := by
      refine sum_congr rfl fun B hB => ?_
      obtain ⟨hD, hTB⟩ := mem_filter.mp hB
      unfold extensions
      rw [card_filter_powersetCard_subset T B 4 hTB hT, hd.1 B hD]
    _ = (extensions univ).card := by rw [← card_biUnion unique, cover]
    _ = _ := by
      unfold extensions
      rw [card_filter_powersetCard_subset T univ 4 (subset_univ T) hT]
      simp [Pt]

theorem countKept {a b : Pt} {D : Family} (hab : a ≠ b) (hd : Design D) :
    (kept a b D).card = 684 := by
  have total := countExtensions hd ∅ (by simp)
  have throughA := countExtensions hd {a} (by simp)
  have throughB := countExtensions hd {b} (by simp)
  have throughBoth := countExtensions hd {a, b} (by simp [hab])
  norm_num [degree, hab, Nat.choose, insert_subset_iff] at total throughA throughB throughBoth
  let A := D.filter (a ∈ ·)
  let B := D.filter (b ∈ ·)
  have both : A ∩ B = D.filter (fun Q => a ∈ Q ∧ b ∈ Q) := by
    ext Q
    simp [A, B]
    tauto
  have remaining : kept a b D = D \ (A ∪ B) := by
    ext Q
    simp [kept, A, B]
    tauto
  have sizes := card_union_add_card_inter A B
  rw [both] at sizes
  rw [remaining, card_sdiff_of_subset (union_subset (filter_subset _ _) (filter_subset _ _))]
  unfold A B at sizes
  omega

end Reduction21
