import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau562TailSegments1To160.Rows41to80.value :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 562 1200) 160 40 40 = 108388750787 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
