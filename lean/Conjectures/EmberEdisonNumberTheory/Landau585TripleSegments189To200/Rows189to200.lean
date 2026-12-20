import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments189To200.Rows189to200.value :
    Landau.weightedTripleChunk 1200 300 585 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 585 - 3) (72 * 1200 * 300)) 188 12 = 57152309230 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
