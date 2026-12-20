import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments297To299.Rows297to299.value :
    Landau.weightedTripleChunk 1200 300 585 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 585 - 3) (72 * 1200 * 300)) 296 3 = 19232485174 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
