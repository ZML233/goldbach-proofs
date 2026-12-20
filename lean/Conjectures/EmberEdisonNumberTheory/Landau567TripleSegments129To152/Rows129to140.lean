import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau567TripleSegments129To152.Rows129to140.value :
    Landau.weightedTripleChunk 1200 300 567 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 567 - 3) (72 * 1200 * 300)) 128 12 = 35925782853 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
