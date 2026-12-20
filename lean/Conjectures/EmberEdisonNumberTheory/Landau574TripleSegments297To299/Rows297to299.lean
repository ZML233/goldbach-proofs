import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau574TripleSegments297To299.Rows297to299.value :
    Landau.weightedTripleChunk 1200 300 574 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 574 - 3) (72 * 1200 * 300)) 296 3 = 18305481650 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
