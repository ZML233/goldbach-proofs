import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tail120.value :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 591 1200) 160 120 20 = 0 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
