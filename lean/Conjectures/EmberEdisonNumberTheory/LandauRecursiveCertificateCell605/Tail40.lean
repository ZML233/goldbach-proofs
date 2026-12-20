import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell605.Tail40 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 605 1200) 160 40 40 = 98088374876 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
