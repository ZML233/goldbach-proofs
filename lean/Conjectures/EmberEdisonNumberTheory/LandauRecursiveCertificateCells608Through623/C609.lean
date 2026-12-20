import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C609T1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C609T2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C609T3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C609T4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C609T5
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C609Tail

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C609

set_option maxRecDepth 10000 in
private theorem trEq : Landau.weightedTripleLower 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) = 1200011365200 := by
  let lengths : List Nat := [120, 60, 48, 36, 35]
  rw [Landau.weightedTripleLower_eq_chunks 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) lengths (by decide)]
  change ([Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 0 120,
    Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 120 60,
    Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 180 48,
    Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 228 36,
    Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 264 35] : List Nat).sum = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C609T1.val, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C609T2.val, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C609T3.val, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C609T4.val, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C609T5.val]
  rfl

set_option maxRecDepth 10000 in
private theorem dataEq : Landau.recursiveCellData 1200 300 160 609 = ⟨408119661996, 449025725199, 1450763740052⟩ := by
  dsimp only [Landau.recursiveCellData]
  have ha : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 609) ∨ 1200 ≤ 609 + 1) := by decide
  have hw : 4 * 1200 + 5 * 609 - 3 ≠ 0 := by decide
  rw [ite_eq_right ha, ite_eq_right hw, trEq, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C609Tail.val]
  decide +kernel

theorem val : Landau.recursiveCertificateDataRange 1200 300 160 609 1 = ⟨408119661996, 449025725199, 1450763740052, 1⟩ := by
  rw [Landau.CertificateCell736Replay.oneCell 609, dataEq]
  rfl

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C609
