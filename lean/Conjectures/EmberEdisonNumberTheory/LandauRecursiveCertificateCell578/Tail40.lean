import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Tail40 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 578 1200) 160 40 40 = 104495909842 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
