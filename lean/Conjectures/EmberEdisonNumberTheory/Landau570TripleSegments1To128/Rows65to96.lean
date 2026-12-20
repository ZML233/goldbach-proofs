import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau570TripleSegments1To128.Rows65to96.value :
    Landau.weightedTripleChunk 1200 300 570 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 570 - 3) (72 * 1200 * 300)) 64 32 = 56183750253 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
