import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows4.replay :
    Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 606 1200) 160 40 10 = 48732894810 := by
  decide +kernel
