import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.FaceTable0
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.FaceTable1
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.FaceTable2
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.FaceTable3

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Symbols Physical186.SourceCertificate.OuterR00AllSigns

namespace Outer186OrderTwo.Face
noncomputable section

abbrev ProdKey := Fin 3 × Basis × Basis
abbrev ProdCell := Σ k : ProdKey, {z : ℕ × ℕ // z = productFromEnds k.1 k.2.1 k.2.2}

noncomputable def readProds : List ProdCell → FaceTable
  | [], s, u, v => fullSigns s u v
  | c :: cs, s, u, v =>
    if c.1.1 = s ∧ c.1.2.1 = u ∧ c.1.2.2 = v then c.2.val else readProds cs s u v

theorem readProds_eq (cs : List ProdCell) (s : Fin 3) (u v : Basis) :
    readProds cs s u v = fullSigns s u v := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [readProds]
    split
    · rename_i h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact c.2.property.trans (productFromEnds_eq _ _ _)
    · exact ih

noncomputable def faceTbl : FaceTable := readProds [
  ⟨(1, 0, 0), p1_0_0⟩,
  ⟨(1, 0, 1), p1_0_1⟩,
  ⟨(1, 0, 2), p1_0_2⟩,
  ⟨(1, 0, 3), p1_0_3⟩,
  ⟨(1, 0, 4), p1_0_4⟩,
  ⟨(1, 0, 5), p1_0_5⟩,
  ⟨(1, 0, 6), p1_0_6⟩,
  ⟨(1, 0, 7), p1_0_7⟩,
  ⟨(1, 0, 8), p1_0_8⟩,
  ⟨(1, 0, 9), p1_0_9⟩,
  ⟨(1, 0, 10), p1_0_10⟩,
  ⟨(1, 1, 1), p1_1_1⟩,
  ⟨(1, 1, 2), p1_1_2⟩,
  ⟨(1, 1, 3), p1_1_3⟩,
  ⟨(1, 1, 4), p1_1_4⟩,
  ⟨(1, 1, 5), p1_1_5⟩,
  ⟨(1, 1, 6), p1_1_6⟩,
  ⟨(1, 1, 7), p1_1_7⟩,
  ⟨(1, 1, 8), p1_1_8⟩,
  ⟨(1, 1, 9), p1_1_9⟩,
  ⟨(1, 1, 10), p1_1_10⟩,
  ⟨(1, 2, 2), p1_2_2⟩,
  ⟨(1, 2, 3), p1_2_3⟩,
  ⟨(1, 2, 4), p1_2_4⟩,
  ⟨(1, 2, 5), p1_2_5⟩,
  ⟨(1, 2, 6), p1_2_6⟩,
  ⟨(1, 2, 7), p1_2_7⟩,
  ⟨(1, 2, 8), p1_2_8⟩,
  ⟨(1, 2, 9), p1_2_9⟩,
  ⟨(1, 2, 10), p1_2_10⟩,
  ⟨(1, 3, 3), p1_3_3⟩,
  ⟨(1, 3, 4), p1_3_4⟩,
  ⟨(1, 3, 5), p1_3_5⟩,
  ⟨(1, 3, 6), p1_3_6⟩,
  ⟨(1, 3, 7), p1_3_7⟩,
  ⟨(1, 3, 8), p1_3_8⟩,
  ⟨(1, 3, 9), p1_3_9⟩,
  ⟨(1, 3, 10), p1_3_10⟩,
  ⟨(1, 4, 4), p1_4_4⟩,
  ⟨(1, 4, 5), p1_4_5⟩,
  ⟨(1, 4, 6), p1_4_6⟩,
  ⟨(1, 4, 7), p1_4_7⟩,
  ⟨(1, 4, 8), p1_4_8⟩,
  ⟨(1, 4, 9), p1_4_9⟩,
  ⟨(1, 4, 10), p1_4_10⟩,
  ⟨(1, 5, 5), p1_5_5⟩,
  ⟨(1, 5, 6), p1_5_6⟩,
  ⟨(1, 5, 7), p1_5_7⟩,
  ⟨(1, 5, 8), p1_5_8⟩,
  ⟨(1, 5, 9), p1_5_9⟩,
  ⟨(1, 5, 10), p1_5_10⟩,
  ⟨(1, 6, 6), p1_6_6⟩,
  ⟨(1, 6, 7), p1_6_7⟩,
  ⟨(1, 6, 8), p1_6_8⟩,
  ⟨(1, 6, 9), p1_6_9⟩,
  ⟨(1, 6, 10), p1_6_10⟩,
  ⟨(1, 7, 7), p1_7_7⟩,
  ⟨(1, 7, 8), p1_7_8⟩,
  ⟨(1, 7, 9), p1_7_9⟩,
  ⟨(1, 7, 10), p1_7_10⟩,
  ⟨(1, 8, 8), p1_8_8⟩,
  ⟨(1, 8, 9), p1_8_9⟩,
  ⟨(1, 8, 10), p1_8_10⟩,
  ⟨(1, 9, 9), p1_9_9⟩,
  ⟨(1, 9, 10), p1_9_10⟩,
  ⟨(1, 10, 10), p1_10_10⟩,
  ⟨(2, 0, 0), p2_0_0⟩,
  ⟨(2, 0, 1), p2_0_1⟩,
  ⟨(2, 0, 2), p2_0_2⟩,
  ⟨(2, 0, 3), p2_0_3⟩,
  ⟨(2, 0, 4), p2_0_4⟩,
  ⟨(2, 0, 5), p2_0_5⟩,
  ⟨(2, 0, 6), p2_0_6⟩,
  ⟨(2, 0, 7), p2_0_7⟩,
  ⟨(2, 0, 8), p2_0_8⟩,
  ⟨(2, 0, 9), p2_0_9⟩,
  ⟨(2, 0, 10), p2_0_10⟩,
  ⟨(2, 1, 1), p2_1_1⟩,
  ⟨(2, 1, 2), p2_1_2⟩,
  ⟨(2, 1, 3), p2_1_3⟩,
  ⟨(2, 1, 4), p2_1_4⟩,
  ⟨(2, 1, 5), p2_1_5⟩,
  ⟨(2, 1, 6), p2_1_6⟩,
  ⟨(2, 1, 7), p2_1_7⟩,
  ⟨(2, 1, 8), p2_1_8⟩,
  ⟨(2, 1, 9), p2_1_9⟩,
  ⟨(2, 1, 10), p2_1_10⟩,
  ⟨(2, 2, 2), p2_2_2⟩,
  ⟨(2, 2, 3), p2_2_3⟩,
  ⟨(2, 2, 4), p2_2_4⟩,
  ⟨(2, 2, 5), p2_2_5⟩,
  ⟨(2, 2, 6), p2_2_6⟩,
  ⟨(2, 2, 7), p2_2_7⟩,
  ⟨(2, 2, 8), p2_2_8⟩,
  ⟨(2, 2, 9), p2_2_9⟩,
  ⟨(2, 2, 10), p2_2_10⟩,
  ⟨(2, 3, 3), p2_3_3⟩,
  ⟨(2, 3, 4), p2_3_4⟩,
  ⟨(2, 3, 5), p2_3_5⟩,
  ⟨(2, 3, 6), p2_3_6⟩,
  ⟨(2, 3, 7), p2_3_7⟩,
  ⟨(2, 3, 8), p2_3_8⟩,
  ⟨(2, 3, 9), p2_3_9⟩,
  ⟨(2, 3, 10), p2_3_10⟩,
  ⟨(2, 4, 4), p2_4_4⟩,
  ⟨(2, 4, 5), p2_4_5⟩,
  ⟨(2, 4, 6), p2_4_6⟩,
  ⟨(2, 4, 7), p2_4_7⟩,
  ⟨(2, 4, 8), p2_4_8⟩,
  ⟨(2, 4, 9), p2_4_9⟩,
  ⟨(2, 4, 10), p2_4_10⟩,
  ⟨(2, 5, 5), p2_5_5⟩,
  ⟨(2, 5, 6), p2_5_6⟩,
  ⟨(2, 5, 7), p2_5_7⟩,
  ⟨(2, 5, 8), p2_5_8⟩,
  ⟨(2, 5, 9), p2_5_9⟩,
  ⟨(2, 5, 10), p2_5_10⟩,
  ⟨(2, 6, 6), p2_6_6⟩,
  ⟨(2, 6, 7), p2_6_7⟩,
  ⟨(2, 6, 8), p2_6_8⟩,
  ⟨(2, 6, 9), p2_6_9⟩,
  ⟨(2, 6, 10), p2_6_10⟩,
  ⟨(2, 7, 7), p2_7_7⟩,
  ⟨(2, 7, 8), p2_7_8⟩,
  ⟨(2, 7, 9), p2_7_9⟩,
  ⟨(2, 7, 10), p2_7_10⟩,
  ⟨(2, 8, 8), p2_8_8⟩,
  ⟨(2, 8, 9), p2_8_9⟩,
  ⟨(2, 8, 10), p2_8_10⟩,
  ⟨(2, 9, 9), p2_9_9⟩,
  ⟨(2, 9, 10), p2_9_10⟩,
  ⟨(2, 10, 10), p2_10_10⟩
]

theorem faceTbl_eq (s : Fin 3) (u v : Basis) : faceTbl s u v = fullSigns s u v :=
  readProds_eq _ s u v

end
end Outer186OrderTwo.Face
