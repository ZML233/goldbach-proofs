import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows5
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows6
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows7
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows8
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows9
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows10
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows11
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows12
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows13
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows14
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows15
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows16
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows17
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows18
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows19
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows20
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows21
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows5
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows6
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows7
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows8
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows9
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows10
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows11
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows12
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows13
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows14
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows15

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.Assemble

open Landau

private def tripleLens : List Nat := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 7]

private theorem tripleChunks :
    chunkSums (fun index => weightedTripleRowTermShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) (index + 1)) tripleLens 0 =
    [weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 0 16, weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 16 16, weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 32 16, weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 48 16, weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 64 16, weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 80 16, weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 96 16, weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 112 16, weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 128 16, weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 144 16, weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 160 12, weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 172 12, weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 184 12, weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 196 12, weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 208 12, weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 220 12, weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 232 12, weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 244 12, weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 256 12, weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 268 12, weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 280 12, weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 292 7] := rfl

private theorem triple_eq :
    weightedTripleLower 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) = 1180135294396 := by
  rw [weightedTripleLower_eq_chunksShared 1200 300 606 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) tripleLens (by decide)]
  rw [tripleChunks]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows0.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows1.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows2.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows3.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows4.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows5.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows6.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows7.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows8.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows9.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows10.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows11.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows12.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows13.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows14.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows15.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows16.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows17.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows18.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows19.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows20.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows21.replay] <;> decide +kernel

private def tailLens : List Nat := [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]

private theorem tailChunks :
    chunkSums (recursiveTailRowLowerFast (recursiveAlphaBounds 606 1200) 160) tailLens 0 =
    [recursiveTailChunkFast (recursiveAlphaBounds 606 1200) 160 0 10, recursiveTailChunkFast (recursiveAlphaBounds 606 1200) 160 10 10, recursiveTailChunkFast (recursiveAlphaBounds 606 1200) 160 20 10, recursiveTailChunkFast (recursiveAlphaBounds 606 1200) 160 30 10, recursiveTailChunkFast (recursiveAlphaBounds 606 1200) 160 40 10, recursiveTailChunkFast (recursiveAlphaBounds 606 1200) 160 50 10, recursiveTailChunkFast (recursiveAlphaBounds 606 1200) 160 60 10, recursiveTailChunkFast (recursiveAlphaBounds 606 1200) 160 70 10, recursiveTailChunkFast (recursiveAlphaBounds 606 1200) 160 80 10, recursiveTailChunkFast (recursiveAlphaBounds 606 1200) 160 90 10, recursiveTailChunkFast (recursiveAlphaBounds 606 1200) 160 100 10, recursiveTailChunkFast (recursiveAlphaBounds 606 1200) 160 110 10, recursiveTailChunkFast (recursiveAlphaBounds 606 1200) 160 120 10, recursiveTailChunkFast (recursiveAlphaBounds 606 1200) 160 130 10, recursiveTailChunkFast (recursiveAlphaBounds 606 1200) 160 140 10, recursiveTailChunkFast (recursiveAlphaBounds 606 1200) 160 150 10] := rfl

private theorem tail_eq :
    recursiveTailLower (recursiveAlphaBounds 606 1200) 160 = 448356976525 := by
  rw [← recursiveTailLowerFast_eq, recursiveTailLowerFast_eq_chunks (recursiveAlphaBounds 606 1200) 160 tailLens (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 606 1200).gammaMin ∧ (recursiveAlphaBounds 606 1200).tauMax < (recursiveAlphaBounds 606 1200).aMin := by decide
  rw [if_pos hguard]
  rw [tailChunks]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows0.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows1.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows2.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows3.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows4.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows5.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows6.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows7.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows8.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows9.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows10.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows11.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows12.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows13.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows14.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows15.replay] <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem cell_eq :
    recursiveCellData 1200 300 160 606 = ⟨415126312186, 448356976525, 1426488537101⟩ := by
  dsimp only [recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 606) ∨ 1200 ≤ 606 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 606 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [triple_eq, tail_eq] <;> decide +kernel

private theorem oneCellRange (start : Nat) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := recursiveCellData 1200 300 160 start
       ⟨0 + cell.saving, 0 + cell.tail, 0 + cell.a3, 0 + if 0 < cell.saving then 1 else 0⟩) := rfl

theorem result : Landau.recursiveCertificateDataRange 1200 300 160 606 1 = ⟨415126312186, 448356976525, 1426488537101, 1⟩ := by
  rw [oneCellRange, cell_eq] <;> decide +kernel

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.Assemble
