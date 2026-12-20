import Conjectures.SteinerFourFiveTwentyOne.TwoPointReduction.Base

noncomputable section

open Finset

namespace Reduction21

private lemma drop_insert {Q S : Block} {x : Pt} (hx : x ∉ Q) (h : Q ⊆ insert x S) :
    Q ⊆ S := by
  intro y hy
  exact (mem_insert.mp (h hy)).resolve_left (fun e => hx (e ▸ hy))

theorem neither {a b : Pt} {P : Family} {c : Block → Bool} (hab : a ≠ b) (hp : Packing a b P) (Q : Block) (hq : Good a b 4 Q) : ∃! B, Built a b P c B ∧ Q ⊆ B := by
  have _ := hab
  have classify (B : Block) (hB : Built a b P c B ∧ Q ⊆ B) :
      (B ∈ P ∧ Q ⊆ B) ∨ (Hole a b P Q ∧ B = insert (if c Q then a else b) Q) := by
    rcases hB with ⟨h, hsub⟩
    rcases h with hP | ⟨R, hR, rfl⟩ | ⟨T, hT, _, rfl⟩
    · exact Or.inl ⟨hP, hsub⟩
    · have hx : (if c R then a else b) ∉ Q := by
        split
        · exact hq.2.1
        · exact hq.2.2
      have heq : Q = R := eq_of_subset_of_card_le (drop_insert hx hsub)
        (le_of_eq (hR.1.1.trans hq.1.symm))
      subst R
      exact Or.inr ⟨hR, rfl⟩
    · have hle := card_le_card (drop_insert hq.2.2 (drop_insert hq.2.1 hsub))
      rw [hq.1, hT.1] at hle
      exact absurd hle (by decide)
  by_cases covered : ∃ B ∈ P, Q ⊆ B
  · obtain ⟨B, hB, hQB⟩ := covered
    refine ⟨B, ⟨Or.inl hB, hQB⟩, ?_⟩
    intro C hC
    rcases classify C hC with ⟨hCP, hQC⟩ | ⟨hole, _⟩
    · by_contra hne
      have hle := (card_le_card (subset_inter hQC hQB)).trans (hp.2 C hCP B hB hne)
      rw [hq.1] at hle
      exact absurd hle (by decide)
    · exact (hole.2 B hB hQB).elim
  · have hole : Hole a b P Q := ⟨hq, fun B hB hQB => covered ⟨B, hB, hQB⟩⟩
    refine ⟨insert (if c Q then a else b) Q,
      ⟨Or.inr (Or.inl ⟨Q, hole, rfl⟩), subset_insert _ _⟩, ?_⟩
    intro C hC
    rcases classify C hC with ⟨hCP, hQC⟩ | ⟨_, heq⟩
    · exact (hole.2 C hCP hQC).elim
    · exact heq

end Reduction21
