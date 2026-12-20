import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau585TailSegments1To160.Rows1to40.value :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 585 1200) 160 0 40 = 341399761009 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
