import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell577.Tail0 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 577 1200) 160 0 40 = 337273859517 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
