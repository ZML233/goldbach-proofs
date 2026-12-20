import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau565TripleSegments249To272.Rows261to272.value :
    Landau.weightedTripleChunk 1200 300 565 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 565 - 3) (72 * 1200 * 300)) 260 12 = 65783369350 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
