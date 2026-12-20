import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C614T1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C614T2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C614T3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C614T4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C614T5
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C614Tail

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C614

set_option maxRecDepth 10000 in
private theorem trEq : Landau.weightedTripleLower 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) = 1234467598425 := by
  let lengths : List Nat := [120, 60, 48, 36, 35]
  rw [Landau.weightedTripleLower_eq_chunks 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) lengths (by decide)]
  change ([Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 0 120,
    Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 120 60,
    Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 180 48,
    Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 228 36,
    Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 264 35] : List Nat).sum = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C614T1.val, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C614T2.val, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C614T3.val, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C614T4.val, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C614T5.val]
  rfl

set_option maxRecDepth 10000 in
private theorem dataEq : Landau.recursiveCellData 1200 300 160 614 = ⟨396772386141, 450136724863, 1492848524927⟩ := by
  dsimp only [Landau.recursiveCellData]
  have ha : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 614) ∨ 1200 ≤ 614 + 1) := by decide
  have hw : 4 * 1200 + 5 * 614 - 3 ≠ 0 := by decide
  rw [ite_eq_right ha, ite_eq_right hw, trEq, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C614Tail.val]
  decide +kernel

theorem val : Landau.recursiveCertificateDataRange 1200 300 160 614 1 = ⟨396772386141, 450136724863, 1492848524927, 1⟩ := by
  rw [Landau.CertificateCell736Replay.oneCell 614, dataEq]
  rfl

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C614
