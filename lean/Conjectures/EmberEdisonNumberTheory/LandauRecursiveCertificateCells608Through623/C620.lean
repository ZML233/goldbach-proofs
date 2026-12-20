import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C620T1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C620T2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C620T3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C620T4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C620T5
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C620Tail

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C620

set_option maxRecDepth 10000 in
private theorem trEq : Landau.weightedTripleLower 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) = 1277060430126 := by
  let lengths : List Nat := [120, 60, 48, 36, 35]
  rw [Landau.weightedTripleLower_eq_chunks 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) lengths (by decide)]
  change ([Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 0 120,
    Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 120 60,
    Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 180 48,
    Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 228 36,
    Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 264 35] : List Nat).sum = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C620T1.val, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C620T2.val, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C620T3.val, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C620T4.val, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C620T5.val]
  rfl

set_option maxRecDepth 10000 in
private theorem dataEq : Landau.recursiveCellData 1200 300 160 620 = ⟨381331666879, 450317287146, 1544888381443⟩ := by
  dsimp only [Landau.recursiveCellData]
  have ha : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 620) ∨ 1200 ≤ 620 + 1) := by decide
  have hw : 4 * 1200 + 5 * 620 - 3 ≠ 0 := by decide
  rw [ite_eq_right ha, ite_eq_right hw, trEq, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C620Tail.val]
  decide +kernel

theorem val : Landau.recursiveCertificateDataRange 1200 300 160 620 1 = ⟨381331666879, 450317287146, 1544888381443, 1⟩ := by
  rw [Landau.CertificateCell736Replay.oneCell 620, dataEq]
  rfl

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C620
