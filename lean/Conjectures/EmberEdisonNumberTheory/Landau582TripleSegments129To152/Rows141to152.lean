import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments129To152.Rows141to152.value :
    Landau.weightedTripleChunk 1200 300 582 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 582 - 3) (72 * 1200 * 300)) 140 12 = 41913098481 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
