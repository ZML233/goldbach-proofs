import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows6.replay :
    Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 606 1200) 160 60 10 = 15464512650 := by
  decide +kernel
