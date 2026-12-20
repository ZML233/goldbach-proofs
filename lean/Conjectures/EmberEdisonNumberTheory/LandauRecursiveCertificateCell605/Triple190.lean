import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell605.Triple190 :
    Landau.weightedTripleChunk 1200 300 605 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 605 - 3) (72 * 1200 * 300)) 190 20 = 109120551409 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
