import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Tail0 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 604 1200) 160 0 40 = 349660488046 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
