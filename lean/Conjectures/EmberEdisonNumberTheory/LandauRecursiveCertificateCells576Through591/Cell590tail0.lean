import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tail0.value :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 590 1200) 160 0 20 = 201030534126 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
