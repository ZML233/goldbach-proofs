import Conjectures.SteinerFourFiveTwentyOne.TwoPointReduction.Base

noncomputable section
open Finset

namespace Reduction21

theorem both {a b : Pt} {P : Family} {c : Block → Bool} (hab : a ≠ b) (hp : Packing a b P)
    (hr : PairLaw a b P) (Q : Block) (hq : Q.card = 4) (ha : a ∈ Q) (hb : b ∈ Q) :
    ∃! B, Built a b P c B ∧ Q ⊆ B := by
  have hb' : b ∈ Q.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  have hpair : Good a b 2 ((Q.erase a).erase b) := by
    refine ⟨?_, ?_, notMem_erase _ _⟩
    · rw [card_erase_of_mem hb', card_erase_of_mem ha, hq]
    · exact fun h => notMem_erase _ _ (mem_of_mem_erase h)
  obtain ⟨T, ⟨hT, hsub, hdeg⟩, huniq⟩ := hr _ hpair
  refine ⟨insert a (insert b T), ⟨Or.inr (Or.inr ⟨T, hT, hdeg, rfl⟩), ?_⟩, ?_⟩
  · exact subset_insert_iff.mpr (subset_insert_iff.mpr hsub)
  rintro B ⟨hB, hQB⟩
  rcases hB with hP | ⟨H, hH, rfl⟩ | ⟨S, hS, hdegS, rfl⟩
  · exact ((hp.1 B hP).2.1 (hQB ha)).elim
  · have ea := (mem_insert.mp (hQB ha)).resolve_right hH.1.2.1
    have eb := (mem_insert.mp (hQB hb)).resolve_right hH.1.2.2
    exact (hab (ea.trans eb.symm)).elim
  · rw [subset_insert_iff, subset_insert_iff] at hQB
    rw [huniq S ⟨hS, hQB, hdegS⟩]

end Reduction21
