import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau564TripleSegments297To299.Rows297to299.value :
    Landau.weightedTripleChunk 1200 300 564 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 564 - 3) (72 * 1200 * 300)) 296 3 = 17517910927 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
