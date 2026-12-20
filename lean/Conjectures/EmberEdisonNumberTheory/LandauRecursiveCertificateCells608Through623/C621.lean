import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C621T1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C621T2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C621T3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C621T4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C621T5
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C621Tail

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C621

set_option maxRecDepth 10000 in
private theorem trEq : Landau.weightedTripleLower 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) = 1284909542501 := by
  let lengths : List Nat := [120, 60, 48, 36, 35]
  rw [Landau.weightedTripleLower_eq_chunks 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) lengths (by decide)]
  change ([Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 0 120,
    Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 120 60,
    Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 180 48,
    Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 228 36,
    Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 264 35] : List Nat).sum = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C621T1.val, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C621T2.val, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C621T3.val, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C621T4.val, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C621T5.val]
  rfl

set_option maxRecDepth 10000 in
private theorem dataEq : Landau.recursiveCellData 1200 300 160 621 = ⟨379603630358, 450523263384, 1554472856937⟩ := by
  dsimp only [Landau.recursiveCellData]
  have ha : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 621) ∨ 1200 ≤ 621 + 1) := by decide
  have hw : 4 * 1200 + 5 * 621 - 3 ≠ 0 := by decide
  rw [ite_eq_right ha, ite_eq_right hw, trEq, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C621Tail.val]
  decide +kernel

theorem val : Landau.recursiveCertificateDataRange 1200 300 160 621 1 = ⟨379603630358, 450523263384, 1554472856937, 1⟩ := by
  rw [Landau.CertificateCell736Replay.oneCell 621, dataEq]
  rfl

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C621
