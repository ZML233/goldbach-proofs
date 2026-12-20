import Conjectures.SteinerFourFiveTwentyOne.TwoPointReduction.Base
noncomputable section
open Finset
namespace Reduction21

private theorem classifyCover {a b : Pt} {P : Family} {c : Block → Bool}
    (hab : a ≠ b) (hp : Packing a b P) (i : Bool) {T B : Block}
    (hg : Good a b 3 T) (hB : Built a b P c B)
    (hsub : insert (if i then a else b) T ⊆ B) :
    (∃ R, (Hole a b P R ∧ T ⊆ R ∧ c R = i) ∧ B = insert (if c R then a else b) R) ∨
    (degree P T = 8 ∧ B = insert a (insert b T)) := by
  obtain ⟨hi, hs⟩ := insert_subset_iff.mp hsub
  have hnot : ∀ {n : ℕ} {U : Block}, Good a b n U → (if i then a else b) ∉ U := by
    intro n U hu
    cases i
    · exact hu.2.2
    · exact hu.2.1
  have drop : ∀ {x : Pt} {U : Block}, x ∉ T → T ⊆ insert x U → T ⊆ U := by
    intro x U hx h y hy
    exact (mem_insert.mp (h hy)).resolve_left (ne_of_mem_of_not_mem hy hx)
  rcases hB with hP | ⟨R, hr, rfl⟩ | ⟨U, hu, hd, rfl⟩
  · exact (hnot (hp.1 B hP) hi).elim
  · have he := (mem_insert.mp hi).resolve_right (hnot hr.1)
    have hc : c R = i := by
      revert he
      cases i <;> cases c R <;> simp [hab, hab.symm]
    refine Or.inl ⟨R, ⟨hr, ?_, hc⟩, rfl⟩
    rw [hc] at hs
    exact drop (hnot hg) hs
  · have htu : T ⊆ U := drop hg.2.2 (drop hg.2.1 hs)
    have he : T = U := eq_of_subset_of_card_le htu (by rw [hu.1, hg.1])
    subst U
    exact Or.inr ⟨hd, rfl⟩

private theorem coverTriple {a b : Pt} {P : Family} {c : Block → Bool}
    (hab : a ≠ b) (hp : Packing a b P) (ht : TripleLaw a b P c)
    (i : Bool) {T : Block} (hg : Good a b 3 T) :
    ∃! B, Built a b P c B ∧ insert (if i then a else b) T ⊆ B := by
  rcases ht T hg with ⟨h8, hn⟩ | ⟨h7, hh⟩
  · refine ⟨insert a (insert b T), ⟨Or.inr (Or.inr ⟨T, hg, h8, rfl⟩), ?_⟩, ?_⟩
    · refine insert_subset_iff.mpr ⟨?_, (subset_insert b T).trans (subset_insert a _)⟩
      cases i <;> simp
    · rintro B ⟨hB, hs⟩
      rcases classifyCover hab hp i hg hB hs with ⟨R, ⟨hr, htr, _⟩, _⟩ | ⟨_, he⟩
      · exact (hn R hr htr).elim
      · exact he
  · obtain ⟨R, ⟨hr, htr, hc⟩, hu⟩ := hh i
    refine ⟨insert (if c R then a else b) R, ⟨Or.inr (Or.inl ⟨R, hr, rfl⟩), ?_⟩, ?_⟩
    · rw [hc]
      exact insert_subset_iff.mpr ⟨mem_insert_self _ _, htr.trans (subset_insert _ _)⟩
    · rintro B ⟨hB, hs⟩
      rcases classifyCover hab hp i hg hB hs with ⟨S, hS, he⟩ | ⟨h8, _⟩
      · rw [he, hu S hS]
      · omega

theorem single {a b : Pt} {P : Family} {c : Block → Bool} (hab : a ≠ b) (hp : Packing a b P) (ht : TripleLaw a b P c) (Q : Block) (hq : Q.card = 4) (hx : (a ∈ Q ∧ b ∉ Q) ∨ (a ∉ Q ∧ b ∈ Q)) : ∃! B, Built a b P c B ∧ Q ⊆ B := by
  rcases hx with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hg : Good a b 3 (Q.erase a) := by
      refine ⟨by rw [card_erase_of_mem ha, hq], notMem_erase _ _, ?_⟩
      exact fun h => hb (mem_of_mem_erase h)
    rw [← insert_erase ha]
    exact coverTriple hab hp ht true hg
  · have hg : Good a b 3 (Q.erase b) := by
      refine ⟨by rw [card_erase_of_mem hb, hq], ?_, notMem_erase _ _⟩
      exact fun h => ha (mem_of_mem_erase h)
    rw [← insert_erase hb]
    exact coverTriple hab hp ht false hg

end Reduction21
