import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tail40.value :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 590 1200) 160 40 20 = 82038649806 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
