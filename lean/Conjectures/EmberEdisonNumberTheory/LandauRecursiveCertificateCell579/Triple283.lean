import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell579.Triple283 :
    Landau.weightedTripleChunk 1200 300 579 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 579 - 3) (72 * 1200 * 300)) 283 16 = 98501869854 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
