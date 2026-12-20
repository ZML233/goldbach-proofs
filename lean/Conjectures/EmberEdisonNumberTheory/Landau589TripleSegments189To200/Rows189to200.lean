import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments189To200.Rows189to200.value :
    Landau.weightedTripleChunk 1200 300 589 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 589 - 3) (72 * 1200 * 300)) 188 12 = 58324758748 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
