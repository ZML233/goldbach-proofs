import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell606.TripleRows6.replay :
    Landau.weightedTripleChunkShared 1200 300 606 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 606 - 3) (72 * 1200 * 300)) 96 16 = 49167823168 := by
  decide +kernel
