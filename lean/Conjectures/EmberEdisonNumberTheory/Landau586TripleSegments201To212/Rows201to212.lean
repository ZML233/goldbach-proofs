import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau586TripleSegments201To212.Rows201to212.value :
    Landau.weightedTripleChunk 1200 300 586 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 586 - 3) (72 * 1200 * 300)) 200 12 = 60949894558 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
