import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau572TripleSegments129To152.Rows129to140.value :
    Landau.weightedTripleChunk 1200 300 572 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 572 - 3) (72 * 1200 * 300)) 128 12 = 37258821235 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
