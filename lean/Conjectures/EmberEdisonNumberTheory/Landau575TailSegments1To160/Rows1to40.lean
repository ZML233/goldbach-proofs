import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau575TailSegments1To160.Rows1to40.value :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 575 1200) 160 0 40 = 336254276036 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
