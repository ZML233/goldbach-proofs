import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows5.replay :
    Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 606 1200) 160 50 10 = 32355232504 := by
  decide +kernel
