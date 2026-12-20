import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple210 :
    Landau.weightedTripleChunk 1200 300 604 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 604 - 3) (72 * 1200 * 300)) 210 20 = 118531121736 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
