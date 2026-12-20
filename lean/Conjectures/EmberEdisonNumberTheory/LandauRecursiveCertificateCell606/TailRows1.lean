import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TailRows1.replay :
    Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 606 1200) 160 10 10 = 95317110202 := by
  decide +kernel
