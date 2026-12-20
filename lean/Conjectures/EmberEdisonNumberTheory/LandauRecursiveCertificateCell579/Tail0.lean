import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell579.Tail0 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 579 1200) 160 0 40 = 338279043080 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
