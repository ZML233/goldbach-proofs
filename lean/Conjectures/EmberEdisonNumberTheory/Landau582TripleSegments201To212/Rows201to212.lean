import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments201To212.Rows201to212.value :
    Landau.weightedTripleChunk 1200 300 582 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 582 - 3) (72 * 1200 * 300)) 200 12 = 59717059352 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
