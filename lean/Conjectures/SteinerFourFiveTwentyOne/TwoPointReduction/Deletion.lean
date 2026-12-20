import Conjectures.SteinerFourFiveTwentyOne.TwoPointReduction.Base

noncomputable section
open Finset
namespace Reduction21

private theorem extendHole {a b : Pt} {D : Family} (hd : Design D)
    {Q : Block} (hQ : Hole a b (kept a b D) Q) :
    insert a Q ∈ D ∨ insert b Q ∈ D := by
  obtain ⟨B, ⟨hB, hQB⟩, _⟩ := hd.2 Q hQ.1.1
  have extend (x : Pt) (hx : x ∉ Q) (hxB : x ∈ B) : insert x Q ∈ D := by
    have heq : insert x Q = B := eq_of_subset_of_card_le (insert_subset hxB hQB) (by
      rw [hd.1 B hB, card_insert_of_notMem hx, hQ.1.1])
    exact heq.symm ▸ hB
  by_cases ha : a ∈ B
  · exact Or.inl (extend a hQ.1.2.1 ha)
  by_cases hb : b ∈ B
  · exact Or.inr (extend b hQ.1.2.2 hb)
  exact (hQ.2 B (mem_filter.mpr ⟨hB, ha, hb⟩) hQB).elim

theorem forward {a b : Pt} {D : Family} (hab : a ≠ b) (hd : Design D) :
    Packing a b (kept a b D) ∧ ∃ c, Color a b (kept a b D) c := by
  constructor
  · constructor
    · intro B hB
      obtain ⟨hD, havoid⟩ := mem_filter.mp hB
      exact ⟨hd.1 B hD, havoid⟩
    · intro B hB C hC hne
      by_contra! h
      obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq (show 4 ≤ (B ∩ C).card from h)
      apply hne
      exact (hd.2 T hcard).unique
        ⟨(mem_filter.mp hB).1, hT.trans inter_subset_left⟩
        ⟨(mem_filter.mp hC).1, hT.trans inter_subset_right⟩
  · let c : Block → Bool := fun Q => decide (insert a Q ∈ D)
    have extension (Q : Block) (hQ : Hole a b (kept a b D) Q) :
        insert (if c Q then a else b) Q ∈ D := by
      by_cases ha : insert a Q ∈ D
      · simp [c, ha]
      · simpa [c, ha] using (extendHole hd hQ).resolve_left ha
    refine ⟨c, ?_⟩
    intro Q R hQ hR hcard heq
    let x := if c Q then a else b
    have avoids {S : Block} (hS : Hole a b (kept a b D) S) : x ∉ S := by
      unfold x
      split
      · exact hS.1.2.1
      · exact hS.1.2.2
    have hT : (insert x (Q ∩ R)).card = 4 := by
      rw [card_insert_of_notMem (fun h => avoids hQ (mem_inter.mp h).1), hcard]
    have hB : insert x Q = insert x R := by
      apply (hd.2 _ hT).unique
      · exact ⟨extension Q hQ, insert_subset_insert x inter_subset_left⟩
      · refine ⟨?_, insert_subset_insert x inter_subset_right⟩
        unfold x
        rw [heq]
        exact extension R hR
    have hQR : Q = R := by
      simpa [avoids hQ, avoids hR] using congrArg (fun B : Block => B.erase x) hB
    rw [← hQR, inter_self, hQ.1.1] at hcard
    contradiction

end Reduction21
