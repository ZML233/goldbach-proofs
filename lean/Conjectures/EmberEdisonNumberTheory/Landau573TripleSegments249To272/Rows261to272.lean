import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau573TripleSegments249To272.Rows261to272.value :
    Landau.weightedTripleChunk 1200 300 573 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 573 - 3) (72 * 1200 * 300)) 260 12 = 68434440480 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
