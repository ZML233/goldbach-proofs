import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tail60.value :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 591 1200) 160 60 20 = 19603438620 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
