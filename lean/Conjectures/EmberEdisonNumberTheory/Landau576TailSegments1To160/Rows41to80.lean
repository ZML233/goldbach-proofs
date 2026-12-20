import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau576TailSegments1To160.Rows41to80.value :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 576 1200) 160 40 40 = 105051443543 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
