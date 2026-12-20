import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612T1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612T2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612T3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612T4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612T5
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612Tail

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612

set_option maxRecDepth 10000 in
private theorem trEq : Landau.weightedTripleLower 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) = 1220434114326 := by
  let lengths : List Nat := [120, 60, 48, 36, 35]
  rw [Landau.weightedTripleLower_eq_chunks 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) lengths (by decide)]
  change ([Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 0 120,
    Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 120 60,
    Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 180 48,
    Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 228 36,
    Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 264 35] : List Nat).sum = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612T1.val, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612T2.val, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612T3.val, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612T4.val, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612T5.val]
  rfl

set_option maxRecDepth 10000 in
private theorem dataEq : Landau.recursiveCellData 1200 300 160 612 = ⟨401184960866, 449675574156, 1475708249905⟩ := by
  dsimp only [Landau.recursiveCellData]
  have ha : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 612) ∨ 1200 ≤ 612 + 1) := by decide
  have hw : 4 * 1200 + 5 * 612 - 3 ≠ 0 := by decide
  rw [ite_eq_right ha, ite_eq_right hw, trEq, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612Tail.val]
  decide +kernel

theorem val : Landau.recursiveCertificateDataRange 1200 300 160 612 1 = ⟨401184960866, 449675574156, 1475708249905, 1⟩ := by
  rw [Landau.CertificateCell736Replay.oneCell 612, dataEq]
  rfl

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612
