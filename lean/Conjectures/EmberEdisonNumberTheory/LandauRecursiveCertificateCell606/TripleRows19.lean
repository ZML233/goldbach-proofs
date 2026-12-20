import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows19.replay :
    Landau.weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 268 12 = 81784159860 := by
  decide +kernel
