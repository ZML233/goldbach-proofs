import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau567TripleSegments297To299.Rows297to299.value :
    Landau.weightedTripleChunk 1200 300 567 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 567 - 3) (72 * 1200 * 300)) 296 3 = 17748834207 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
