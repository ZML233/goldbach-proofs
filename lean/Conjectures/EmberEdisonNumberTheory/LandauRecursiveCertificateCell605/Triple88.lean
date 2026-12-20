import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell605.Triple88 :
    Landau.weightedTripleChunk 1200 300 605 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 605 - 3) (72 * 1200 * 300)) 88 30 = 90375332881 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
