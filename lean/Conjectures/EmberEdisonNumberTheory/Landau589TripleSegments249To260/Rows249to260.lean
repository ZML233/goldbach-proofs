import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments249To260.Rows249to260.value :
    Landau.weightedTripleChunk 1200 300 589 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 589 - 3) (72 * 1200 * 300)) 248 12 = 73029118688 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
