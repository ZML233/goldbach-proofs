import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments225To236.Rows225to236.value :
    Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 224 12 = 67444440629 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
