import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau567TailSegments1To160.Rows81to120.value :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 567 1200) 160 80 40 = 0 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
